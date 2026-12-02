import PriorityBase.D4Wiener
import Spine.Bridges.D4_WIENER_READOUT
import Spine.M07.RegularRepresentation

namespace AttackOnStokes.Bridges.D4_WIENER_READOUT

open ModifiedNSE Set MeasureTheory
open scoped ContDiff

noncomputable section

/-- Component fields restricted to the closed physical observation window. -/
abbrev WindowField (d : ℕ) (T : ℝ) :=
  Icc (0:ℝ) T → Periodic.Torus d → Fin d → ℝ

def heatOperator {d : ℕ} (ν T : ℝ) (u : Physical.Velocity d) : WindowField d T :=
  fun t x i => derivWithin (fun r : ℝ => u r x i) (Ici 0) t.1 -
    ν * ∑ j, Periodic.coordinateDerivative
      (fun y => Periodic.coordinateDerivative (fun z => u t.1 z i) j y) j x

def convectiveTerm {d : ℕ} (T : ℝ) (u : Physical.Velocity d) : WindowField d T :=
  fun t x i => ∑ j, u t.1 x j * Periodic.coordinateDerivative (fun y => u t.1 y i) j x

def pressureGradient {d : ℕ} (T : ℝ) (p : Periodic.Pressure d) : WindowField d T :=
  fun t x i => Periodic.coordinateDerivative (p t.1) i x

/-- Smooth, solenoidal, mean-zero restrictions are the paths for which the
calibrated graph coordinates agree with the physical trace and Stokes residual. -/
def smoothRestriction {d : ℕ} (T : ℝ) (u : Physical.Velocity d) : Prop :=
  ContDiffOn ℝ ∞ (fun z : ℝ × Periodic.Space d => u z.1 (Periodic.quotientPoint z.2))
    (Icc 0 T ×ˢ (univ : Set (Periodic.Space d))) ∧
  ∀ t ∈ Icc (0 : ℝ) T, (∀ x, Periodic.divergence (u t) x = 0) ∧ (∫ x, u t x) = 0

/-- The periodic graph, Leray projection, signed Duhamel map and uniformly
conditioned dense reference charts at one viscosity and horizon. The two
coordinate identities for smooth restrictions apply to arbitrary smooth
solenoidal paths, independently of any momentum equation. -/
structure Calibration (d : ℕ) (ν T : ℝ) (X F : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [AddCommGroup F] where
  restriction : Physical.Velocity d → X
  coords : X →+ Physical.Field d × F
  coords_injective : Function.Injective coords
  project : WindowField d T →+ F
  project_gradient : ∀ p : Periodic.Pressure d,
    ContDiffOn ℝ ∞ (fun z : ℝ × Periodic.Space d => p z.1 (Periodic.quotientPoint z.2))
      (Icc 0 T ×ˢ (univ : Set (Periodic.Space d))) → project (pressureGradient T p) = 0
  heat : Physical.Field d → X
  coords_heat : ∀ a, coords (heat a) = (a, 0)
  Q : X →L[ℝ] (X →L[ℝ] X)
  coords_restriction : ∀ u, smoothRestriction T u →
    coords (restriction u) = (u 0, project (heatOperator ν T u))
  coords_duhamel : ∀ u, smoothRestriction T u →
    coords (Q (restriction u) (restriction u)) = (0, -project (convectiveTerm T u))
  smoothRef : X → Prop
  approximation : GGHRegularReferenceApproximation Q heat (fun x => (coords x).1)
    Periodic.Admissible smoothRef

variable {d : ℕ} {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [AddCommGroup F]

omit [CompleteSpace X] in
theorem graph_hit {ν T : ℝ} (C : Calibration d ν T X F) {a u p}
    (h : Periodic.ClassicalOn ν a u p (T+1)) :
    criticalDuhamelGraph C.Q (C.restriction u) = C.heat a := by
  have inside {t : ℝ} (ht : t ∈ Icc 0 T) : t ∈ Ico 0 (T+1) := ⟨ht.1, by linarith [ht.2]⟩
  have sm : smoothRestriction T u :=
    ⟨h.smooth_velocity.mono (fun _ hz => ⟨inside hz.1, hz.2⟩),
     fun t ht => ⟨h.solenoidal t (inside ht), h.mean_zero t (inside ht)⟩⟩
  have balance : heatOperator ν T u = -convectiveTerm T u - pressureGradient T p := by
    funext t x i
    have hm := h.equation t.1 (inside t.2) x i
    change _ = -(∑ j, u t.1 x j * Periodic.coordinateDerivative (fun y => u t.1 y i) j x) -
      Periodic.coordinateDerivative (p t.1) i x
    unfold heatOperator
    linarith only [hm]
  apply C.coords_injective
  rw [criticalDuhamelGraph, map_sub, C.coords_restriction u sm, C.coords_duhamel u sm,
    C.coords_heat, balance, map_sub, map_neg, C.project_gradient p (h.smooth_pressure.mono (fun _ hz => ⟨inside hz.1, hz.2⟩)), h.initial]
  simp

/-- Each packed chart keeps its viscosity and horizon as well as its native
strict admission proof and its own center-plus-correction readout. -/
abbrev Pos := {r : ℝ // 0 < r}

abbrev Witness (family : ∀ ν T : Pos, Calibration d ν.1 T.1 X F) :=
  Σ ν : Pos, Σ T : Pos, GGHRegularRepresentative (family ν T).Q (family ν T).heat
    (fun x => ((family ν T).coords x).1) Periodic.Admissible (family ν T).smoothRef

def calibratedContext (family : ∀ ν T : Pos, Calibration d ν.1 T.1 X F) :
    Context (Physical.Field d) (Witness family) where
  dim := d
  weightedSum := ViscosityUnion.initialMoment
  admissible := ViscosityUnion.smoothData d
  hit ν T w := w.1.1 = ν ∧ w.2.1.1 = T ∧
    GGHGraphRegular (family w.1 w.2.1).Q (family w.1 w.2.1).heat w.2.2.readout
  strict ν T w := w.1.1 = ν ∧ w.2.1.1 = T ∧ StrictCriticalAdmission w.2.2.chart.beta
    ‖w.2.2.chart.response ((family w.1 w.2.1).heat w.2.2.readout -
      criticalDuhamelGraph (family w.1 w.2.1).Q w.2.2.chart.reference)‖
  trace w := w.2.2.readout

/-- Choose the physical pair before the horizon. Each chart represents the
restriction of that same solution, with its original physical datum. -/
theorem native_same_solution (family : ∀ ν T : Pos, Calibration d ν.1 T.1 X F) (ν : Pos)
    (a : Physical.Field d) (ha : Periodic.Admissible a) (habove : ViscosityUnion.viscosityThreshold a < ν.1) :
    ∃ (u : Physical.Velocity d) (p : Periodic.Pressure d),
      (∀ H : ℝ, 0 < H → Periodic.ClassicalOn ν.1 a u p H) ∧
      ∀ T : Pos, let C := family ν T
        criticalDuhamelGraph C.Q (C.restriction u) = C.heat a ∧
        ∃ w : GGHRegularRepresentative C.Q C.heat (fun x => (C.coords x).1)
          Periodic.Admissible C.smoothRef, w.readout = a := by
  obtain ⟨u, p, allT⟩ := regular_above_fourier_threshold a ha ν.1 habove
  refine ⟨u, p, allT, ?_⟩
  intro T
  let C := family ν T
  have hh := graph_hit C (allT (T.1+1) (by linarith [T.2]))
  exact ⟨hh, GGH_REGULAR_REPRESENTATION_SURJ C.Q C.heat (fun x => (C.coords x).1)
    Periodic.Admissible C.smoothRef C.approximation a ⟨_, hh⟩⟩

theorem native_conclusion (family : ∀ ν T : Pos, Calibration d ν.1 T.1 X F) :
    conclusion (calibratedContext family) := by
  intro a ha ν T hν habove hT
  let v : Pos := ⟨ν,hν⟩
  let H : Pos := ⟨T,hT⟩
  let C := family v H
  obtain ⟨u, _, _, windows⟩ := native_same_solution family v a ha habove
  obtain ⟨hh,w,hw⟩ := windows H
  refine ⟨⟨v,H,w⟩, ⟨rfl,rfl,?_⟩, ⟨rfl,rfl,w.admitted⟩, hw⟩
  change GGHGraphRegular C.Q C.heat w.readout
  exact hw.symm ▸ (show GGHGraphRegular C.Q C.heat a from ⟨_, hh⟩)

#print axioms graph_hit
#print axioms native_same_solution
#print axioms native_conclusion

end
end AttackOnStokes.Bridges.D4_WIENER_READOUT
