import Spine.Bridges.WeakQFDimensionalGeneralisation
import Spine.Bridges.M6_2
import Spine.Bridges.M5_3
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Dimensional QFA/QFB -> global GGH -> MMSM

Conditional receiving theorem; source preparation, not a work-pass receipt.
The squared physical Fourier charges use the actual lattice and Plancherel
coefficients of WeakQFDimensional. The normalized action is an extended
nonnegative integral, so divergence cannot disappear by conversion to Real.

Analytical inputs: weak existence, uniform critical admission, physical
restart including the quantitative action bound, same-path global graph
lift, native Stokes/Fréchet calibration, two-sided response and smooth
reference density, and almost-sure finite prefix control. The probability
law is fixed independently of viscosity, horizons and budgets. The law,
data core and compatible smooth path topology must be the prescribed
native ones. No claim that bounded sections are vector spaces or Lie
subalgebras is made. Local Lie transport is on the smooth tangent fibre.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.DimensionalGGHMMSM

open MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace BigOperators
open D3_QFB.EnergyPath WeakQFDimensional

noncomputable section

/-- Homogeneous squared Sobolev norm of order m/2 on nonzero lattice modes. -/
def torusSq (d m : ℕ) (a : Field (periodic d)) : ℝ≥0∞ :=
  ∑' k : Fin d → ℤ, if k = 0 then 0 else
    ENNReal.ofReal ((2 * Real.pi * ‖latticeVector d k‖)^m *
      ‖torusFourier d a k‖^2)

/-- The corresponding physical full-volume Plancherel norm. -/
def wholeSq (d m : ℕ) (a : Field (euclidean d)) : ℝ≥0∞ :=
  ∫⁻ ξ : Vec d, ENNReal.ofReal
    ((2 * Real.pi * ‖ξ‖)^m * ‖wholeFourier d a ξ‖^2)

def criticalThreshold (D ν : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((ν / (2 * D))^2)

def tailCap (D : ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 / (16 * D^4))

def horizon (n : ℕ) : ℝ := (n : ℝ) + 1

section Physical

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    (M : Space d Ω)

/-- mid is the squared norm of order (d-1)/2. -/
def action (mid : Field M → ℝ≥0∞) (ν : ℝ)
    (u : ℝ → Field M) (I : Set ℝ) : ℝ≥0∞ :=
  ∫⁻ t in I, (mid (u t))^2 / ENNReal.ofReal (ν^3)

/-- The same uniform native Q operator, applied to the squared critical norm. -/
def HilbertAdmission (charge : Field M → ℝ≥0∞) (D ν : ℝ) : Prop :=
  ∀ a : Field M, Admissible M a →
    ∃ T : ℝ, 0 < T ∧ Q M charge ν T a < criticalThreshold D ν

def CriticalRestartClause (charge : Field M → ℝ≥0∞) (D ν : ℝ)
    (P : (a : Field M) → LHPath M ν a → ℝ → Prop) : Prop :=
  ∀ (a : Field M) (p : LHPath M ν a) (s : ℝ),
    0 < s → good M p.2 s → charge (p.1 s) < criticalThreshold D ν →
      ∀ δ : ℝ, s < δ → P a p δ

structure HilbertRestartInputs (charge mid : Field M → ℝ≥0∞)
    (D ν : ℝ) : Prop where
  smooth : CriticalRestartClause M charge D ν
    (fun _ p δ => smoothTail M ν p.1 δ)
  energy : CriticalRestartClause M charge D ν
    (fun _ p δ => TailEnergy M p δ)
  future : CriticalRestartClause M charge D ν
    (fun _ p δ => UniqueFuture M p δ)
  budget : CriticalRestartClause M charge D ν
    (fun _ p δ => action M mid ν p.1 (Ici δ) ≤ tailCap D)

def HilbertConclusion (charge mid : Field M → ℝ≥0∞) (D ν : ℝ) : Prop :=
  ∀ a : Field M, Admissible M a →
    Nonempty (LHPath M ν a) ∧
    ∃ T : ℝ, 0 < T ∧ Q M charge ν T a < criticalThreshold D ν ∧
      ∀ (p : LHPath M ν a) (δ : ℝ), T < δ →
        smoothTail M ν p.1 δ ∧ TailEnergy M p δ ∧ UniqueFuture M p δ ∧
        action M mid ν p.1 (Ici δ) ≤ tailCap D

theorem hilbertConclusion_of_admission
    (charge mid : Field M → ℝ≥0∞) (D ν : ℝ)
    (existsPath : WeakExistence M ν)
    (admission : HilbertAdmission M charge D ν)
    (restart : HilbertRestartInputs M charge mid D ν) :
    HilbertConclusion M charge mid D ν := by
  intro a ha
  obtain ⟨T, hT, hQ⟩ := admission a ha
  refine ⟨existsPath a ha, T, hT, hQ, ?_⟩
  intro p δ hδ
  obtain ⟨s, hs, hg, hc⟩ := exists_good_wiener_restart M charge hQ p
  have hsd := hs.2.trans hδ
  exact ⟨restart.smooth a p s hs.1 hg hc δ hsd,
    restart.energy a p s hs.1 hg hc δ hsd,
    restart.future a p s hs.1 hg hc δ hsd,
    restart.budget a p s hs.1 hg hc δ hsd⟩

/-- The extra uniform analytic upgrade needed to consume the compiled
weak Wiener QF endpoint; it is not inferred from mere eventual smoothness. -/
def WienerUpgrade (W charge : Field M → ℝ≥0∞) (c D ν : ℝ) : Prop :=
  ∀ (a : Field M) (T : ℝ), Admissible M a → 0 < T →
    Q M W ν T a < ENNReal.ofReal (c * ν) →
    ∃ T' : ℝ, T < T' ∧ Q M charge ν T' a < criticalThreshold D ν

theorem hilbertConclusion_of_wiener
    (W charge mid : Field M → ℝ≥0∞) (c D ν : ℝ)
    (weak : WeakConclusion M W c ν)
    (upgrade : WienerUpgrade M W charge c D ν)
    (restart : HilbertRestartInputs M charge mid D ν) :
    HilbertConclusion M charge mid D ν := by
  apply hilbertConclusion_of_admission M charge mid D ν
    (fun a ha => (weak a ha).1) _ restart
  intro a ha
  obtain ⟨T, hT, hQ, _⟩ := (weak a ha).2
  obtain ⟨T', hTT', hQ'⟩ := upgrade a T ha hT hQ
  exact ⟨T', hT.trans hTT', hQ'⟩

/-- A finite-prefix section requires an actual original-trace LH path.
The Q bound is uniform over all paths; no unrelated tail can be substituted. -/
def sectionSet {S : Type*} (datum : S → Field M)
    (charge mid : Field M → ℝ≥0∞) (D ν : ℝ) (n k : ℕ) : Set S :=
  {a | ∃ T : ℝ, 0 < T ∧ T < horizon n ∧
    Q M charge ν T (datum a) < criticalThreshold D ν ∧
    ∃ p : LHPath M ν (datum a),
      action M mid ν p.1 (Icc 0 (horizon n)) ≤ ENNReal.ofReal (k : ℝ)}

def sectionUnion {S : Type*} (datum : S → Field M)
    (charge mid : Field M → ℝ≥0∞) (D ν : ℝ) : Set S :=
  ⋃ n : ℕ, ⋃ k : ℕ, sectionSet M datum charge mid D ν n k

/-- The entire action of the same original path is controlled by its two pieces. -/
theorem globalAction_le (mid : Field M → ℝ≥0∞) (ν : ℝ)
    (u : ℝ → Field M) (T : ℝ) :
    action M mid ν u (Ici 0) ≤
      action M mid ν u (Icc 0 T) + action M mid ν u (Ici T) := by
  unfold action
  have hs : Ici (0 : ℝ) ⊆ Icc 0 T ∪ Ici T := by
    intro t ht
    rcases le_total t T with h | h
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr h
  exact (lintegral_mono_set hs).trans (lintegral_union_le _ _ _)

theorem section_globalAction {S : Type*} (datum : S → Field M)
    (charge mid : Field M → ℝ≥0∞) (D ν : ℝ)
    (restart : HilbertRestartInputs M charge mid D ν)
    {n k : ℕ} {a : S} (ha : a ∈ sectionSet M datum charge mid D ν n k) :
    ∃ p : LHPath M ν (datum a),
      action M mid ν p.1 (Ici 0) ≤ ENNReal.ofReal (k : ℝ) + tailCap D := by
  obtain ⟨T, _, hTn, hQ, p, hp⟩ := ha
  obtain ⟨s, hs, hg, hc⟩ := exists_good_wiener_restart M charge hQ p
  have tail := restart.budget (datum a) p s hs.1 hg hc (horizon n)
    (hs.2.trans hTn)
  exact ⟨p, (globalAction_le M mid ν p.1 (horizon n)).trans (add_le_add hp tail)⟩

/-- Cofinal integer horizons and integer budgets suffice. Prefix control
is stated independently of the QF admission result. -/
theorem mem_sectionUnion_of_prefix {S : Type*} (datum : S → Field M)
    (charge mid : Field M → ℝ≥0∞) (D ν : ℝ)
    (qf : HilbertConclusion M charge mid D ν)
    {a : S} (ha : Admissible M (datum a))
    (prefixControl : ∀ n : ℕ, ∃ p : LHPath M ν (datum a),
      action M mid ν p.1 (Icc 0 (horizon n)) < ⊤) :
    a ∈ sectionUnion M datum charge mid D ν := by
  obtain ⟨T, hT, hQ, _⟩ := (qf (datum a) ha).2
  obtain ⟨n, hn⟩ := exists_nat_gt T
  have hTn : T < horizon n := by unfold horizon; linarith
  obtain ⟨p, hp⟩ := prefixControl n
  let A := action M mid ν p.1 (Icc 0 (horizon n))
  have hA : A < ⊤ := hp
  obtain ⟨k, hk⟩ := exists_nat_gt A.toReal
  have hb : A ≤ ENNReal.ofReal (k : ℝ) := calc
    A = ENNReal.ofReal A.toReal := (ENNReal.ofReal_toReal hA.ne).symm
    _ ≤ ENNReal.ofReal (k : ℝ) := ENNReal.ofReal_le_ofReal hk.le
  exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨k, T, hT, hTn, hQ, p, hb⟩⟩

theorem section_mass_one {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ] (datum : S → Field M)
    (charge mid : Field M → ℝ≥0∞) (D ν : ℝ)
    (qf : HilbertConclusion M charge mid D ν)
    (admissible : ∀ a : S, Admissible M (datum a))
    (measurable : ∀ n k, MeasurableSet (sectionSet M datum charge mid D ν n k))
    (prefixControl : ∀ᵐ a ∂μ, ∀ n : ℕ, ∃ p : LHPath M ν (datum a),
      action M mid ν p.1 (Icc 0 (horizon n)) < ⊤) :
    μ (sectionUnion M datum charge mid D ν) = 1 := by
  have hm : MeasurableSet (sectionUnion M datum charge mid D ν) :=
    MeasurableSet.iUnion (fun n => MeasurableSet.iUnion (measurable n))
  have he : ∀ᵐ a ∂μ, a ∈ sectionUnion M datum charge mid D ν := by
    filter_upwards [prefixControl] with a hp
    exact mem_sectionUnion_of_prefix M datum charge mid D ν qf (admissible a) hp
  exact (mem_ae_iff_prob_eq_one₀ hm.nullMeasurableSet).mp he

end Physical

/-- Hilbert QFB and QFA work in every finite dimension >=2.
The planar whole-space case uses a critical L² restart input, not a
claim that the previous d>=3 Wiener theorem covered that endpoint. -/
theorem QFB_GGH_DIMENSIONAL_EXTENSION
    (D : ℕ → ℝ) (hD : ∀ d : ℕ, 2 ≤ d → 0 < D d)
    (existsPath : ∀ d : ℕ, 2 ≤ d → ∀ ν : ℝ, 0 < ν →
      WeakExistence (periodic d) ν)
    (admission : ∀ d : ℕ, 2 ≤ d → ∀ ν : ℝ, 0 < ν →
      HilbertAdmission (periodic d) (torusSq d (d-2)) (D d) ν)
    (restart : ∀ d : ℕ, 2 ≤ d → ∀ ν : ℝ, 0 < ν →
      HilbertRestartInputs (periodic d) (torusSq d (d-2)) (torusSq d (d-1)) (D d) ν) :
    ∀ d : ℕ, 2 ≤ d → ∀ ν : ℝ, 0 < ν →
      HilbertConclusion (periodic d) (torusSq d (d-2)) (torusSq d (d-1)) (D d) ν :=
  fun d hd ν hν => hilbertConclusion_of_admission (periodic d) _ _ _ _
    (existsPath d hd ν hν) (admission d hd ν hν) (restart d hd ν hν)

theorem QFA_GGH_DIMENSIONAL_EXTENSION
    (D : ℕ → ℝ) (hD : ∀ d : ℕ, 2 ≤ d → 0 < D d)
    (existsPath : ∀ d : ℕ, 2 ≤ d → ∀ ν : ℝ, 0 < ν →
      WeakExistence (euclidean d) ν)
    (admission : ∀ d : ℕ, 2 ≤ d → ∀ ν : ℝ, 0 < ν →
      HilbertAdmission (euclidean d) (wholeSq d (d-2)) (D d) ν)
    (restart : ∀ d : ℕ, 2 ≤ d → ∀ ν : ℝ, 0 < ν →
      HilbertRestartInputs (euclidean d) (wholeSq d (d-2)) (wholeSq d (d-1)) (D d) ν) :
    ∀ d : ℕ, 2 ≤ d → ∀ ν : ℝ, 0 < ν →
      HilbertConclusion (euclidean d) (wholeSq d (d-2)) (wholeSq d (d-1)) (D d) ν :=
  fun d hd ν hν => hilbertConclusion_of_admission (euclidean d) _ _ _ _
    (existsPath d hd ν hν) (admission d hd ν hν) (restart d hd ν hν)

/-- The half-line Hilbert forcing coordinate. Its scaling is part of the
supplied physical Stokes calibration (including Euclidean low frequencies). -/
abbrev GlobalTarget (H F : Type*) [NormedAddCommGroup F] :=
  WithLp 2 (H × Lp F 2 (volume.restrict (Ici (0 : ℝ))))

section Geometry

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    (M : Space d Ω)
variable {S H X F Z : Type*}
    [TopologicalSpace S] [LieRing S] [Module ℝ S]
    [TopologicalSpace Z] [AddCommGroup Z] [Module ℝ Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- S is the native smooth data core, Z its compatible smooth trajectory
tower. H,X,F are the native critical/trajectory/forcing Hilbert spaces.
The linear Stokes coordinates and all the readouts refer to one model. -/
structure NativeModel where
  stokes : CriticalStokesData H X (GlobalTarget H F)
  incl : S →L[ℝ] H
  inclInjective : Function.Injective incl
  energy : H → Field M
  energyInjective : Function.Injective energy
  observe : X → ℝ → Field M
  observeInitial : ∀ u, observe u 0 = energy (stokes.trace u)
  view : Z →L[ℝ] X
  viewInjective : Function.Injective view
  read : Z →L[ℝ] S
  traceCalibrated : ∀ z, stokes.trace (view z) = incl (read z)
  smoothReference : X → Prop
  solution : S → Z
  response : S → X →L[ℝ] X
  tangent : S → S →L[ℝ] Z

variable (C : NativeModel M (S:=S) (H:=H) (X:=X) (F:=F) (Z:=Z))

def datum (a : S) : Field M := C.energy (C.incl a)

def GraphHit (a : S) (u : X) : Prop :=
  criticalDuhamelGraph C.stokes.circle u = C.stokes.heat (C.incl a)

abbrev Rep := GGHRegularRepresentative C.stokes.circle C.stokes.heat
  C.stokes.trace (fun a => a ∈ range C.incl) C.smoothReference

/-- Exact strict GGH representatives, not an arbitrary regularity predicate. -/
def admitted : Set S := {a | ∃ w : Rep M C, w.readout = C.incl a}

def regular (ν : ℝ) : Set S :=
  {a | ∃ p : LHPath M ν (datum M C a), smoothTail M ν p.1 0}

def J (a : S) : H →L[ℝ] X := (C.response a).comp C.stokes.heat

/-- Remaining native PDE and smooth-chart obligations. The lift keeps
the original physical path, and the graph calibration supplies actual
global classical regularity. Strict admission is derived from inverse
and reference density, not posited as the conclusion of the lift. -/
structure NativeInputs (mid : Field M → ℝ≥0∞) (ν : ℝ) : Prop where
  lift : ∀ (a : S) (p : LHPath M ν (datum M C a)),
    action M mid ν p.1 (Ici 0) < ⊤ →
      ∃ u : X, GraphHit M C a u ∧ ∀ t : ℝ, 0 ≤ t → C.observe u t = p.1 t
  physical : ∀ (a : S) (u : X), GraphHit M C a u →
    ∃ p : LHPath M ν (datum M C a),
      (∀ t : ℝ, 0 ≤ t → C.observe u t = p.1 t) ∧ smoothTail M ν p.1 0
  denseReference : GGHSmoothReferenceDense C.stokes.trace
    (fun a => a ∈ range C.incl) C.smoothReference
  inverse : ∀ (a : H) (u : X), criticalDuhamelGraph C.stokes.circle u = C.stokes.heat a →
    ∃ R : X →L[ℝ] X, (∀ e, gghLinearized C.stokes.circle u (R e) = e) ∧
      (∀ h, R (gghLinearized C.stokes.circle u h) = h)
  unique : ∀ (a : S) (u v : X), GraphHit M C a u → GraphHit M C a v → u = v
  chartHit : ∀ a ∈ admitted M C, GraphHit M C a (C.view (C.solution a))
  chartContinuous : ContinuousOn C.solution (admitted M C)
  responseRight : ∀ a ∈ admitted M C, ∀ e,
    gghLinearized C.stokes.circle (C.view (C.solution a)) (C.response a e) = e
  responseLeft : ∀ a ∈ admitted M C, ∀ h,
    C.response a (gghLinearized C.stokes.circle (C.view (C.solution a)) h) = h
  responseContinuous : ContinuousOn (J M C) (admitted M C)
  tangentCalibrated : ∀ a ∈ admitted M C, ∀ h : S,
    C.view (C.tangent a h) = J M C a (C.incl h)
  denseCore : Dense (range C.incl)
  bracketContinuous : Continuous (fun p : S × S => ⁅p.1,p.2⁆)

theorem graph_trace {a : S} {u : X} (h : GraphHit M C a u) :
    C.stokes.trace u = C.incl a := by
  change criticalDuhamelGraph C.stokes.circle u = C.stokes.heat (C.incl a) at h
  have e := congrArg C.stokes.trace h
  simpa [criticalDuhamelGraph, C.stokes.circle_trace,
    C.stokes.trace_heat] using e

theorem admitted_sound {mid : Field M → ℝ≥0∞} {ν : ℝ}
    (N : NativeInputs M C mid ν) : admitted M C ⊆ regular M C ν := by
  intro a ha
  obtain ⟨w, hw⟩ := ha
  obtain ⟨u, hu⟩ := GGH_REGULAR_REPRESENTATION_SOUND C.stokes.circle
    C.stokes.heat C.stokes.trace (fun b => b ∈ range C.incl) C.smoothReference w
  rw [hw] at hu
  obtain ⟨p, _, hs⟩ := N.physical a u hu
  exact ⟨p, hs⟩

theorem admitted_of_action {mid : Field M → ℝ≥0∞} {ν : ℝ}
    (N : NativeInputs M C mid ν) (a : S) (p : LHPath M ν (datum M C a))
    (finite : action M mid ν p.1 (Ici 0) < ⊤) : a ∈ admitted M C := by
  obtain ⟨u, hu, _⟩ := N.lift a p finite
  let b : {b : H // GGHGraphRegular C.stokes.circle C.stokes.heat b} :=
    ⟨C.incl a, ⟨u, hu⟩⟩
  obtain ⟨w, hw⟩ := GGH_REGULAR_REPRESENTATION_SURJ_OF_INVERSE_DENSITY
    C.stokes.circle C.stokes.heat C.stokes.trace (fun b => b ∈ range C.incl)
    C.smoothReference N.denseReference N.inverse b
  exact ⟨w, congrArg Subtype.val hw⟩

theorem section_admitted {charge mid : Field M → ℝ≥0∞} {D ν : ℝ}
    (restart : HilbertRestartInputs M charge mid D ν)
    (N : NativeInputs M C mid ν) (n k : ℕ) :
    sectionSet M (datum M C) charge mid D ν n k ⊆ admitted M C := by
  intro a ha
  obtain ⟨p, hp⟩ := section_globalAction M (datum M C) charge mid D ν restart ha
  apply admitted_of_action M C N a p
  apply hp.trans_lt
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩

theorem chart_read {mid : Field M → ℝ≥0∞} {ν : ℝ}
    (N : NativeInputs M C mid ν) {a : S} (ha : a ∈ admitted M C) :
    C.read (C.solution a) = a := by
  apply C.inclInjective
  rw [← C.traceCalibrated]
  exact graph_trace M C (N.chartHit a ha)

/-- Two continuous inverse maps on the actual section and its solution
image; no topology is manufactured by transporting the datum topology. -/
def imageHomeomorph {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : A → B) (g : B → A) (s : Set A)
    (hf : ContinuousOn f s) (hg : Continuous g)
    (left : ∀ a ∈ s, g (f a) = a) : s ≃ₜ (f '' s) where
  toFun a := ⟨f a.1, ⟨a.1, a.2, rfl⟩⟩
  invFun b := ⟨g b.1, by
    obtain ⟨a, ha, hab⟩ := b.2
    rw [← hab, left a ha]
    exact ha⟩
  left_inv a := Subtype.ext (left a.1 a.2)
  right_inv b := by
    obtain ⟨a, ha, hab⟩ := b.2
    apply Subtype.ext
    change f (g b.1) = b.1
    rw [← hab, left a ha]
  continuous_toFun := (hf.comp_continuous continuous_subtype_val
    (fun a : s => a.2)).subtype_mk _
  continuous_invFun := (hg.comp continuous_subtype_val).subtype_mk _

/-- The image is the full smooth solution section: uniqueness rules out
a second smooth graph solution with the same original trace. -/
theorem solution_image_iff {mid : Field M → ℝ≥0∞} {ν : ℝ}
    (N : NativeInputs M C mid ν) (s : Set S) (hs : s ⊆ admitted M C) (z : Z) :
    z ∈ C.solution '' s ↔ ∃ a ∈ s, GraphHit M C a (C.view z) := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, N.chartHit a (hs ha)⟩
  · rintro ⟨a, ha, hit⟩
    exact ⟨a, ha, C.viewInjective (N.unique a _ _ (N.chartHit a (hs ha)) hit)⟩

theorem trace_response {mid : Field M → ℝ≥0∞} {ν : ℝ}
    (N : NativeInputs M C mid ν) (a : S) (ha : a ∈ admitted M C) (h : H) :
    C.stokes.trace (J M C a h) = h := by
  have eq := congrArg C.stokes.trace (N.responseRight a ha (C.stokes.heat h))
  simpa [gghLinearized, C.stokes.circle_trace, C.stokes.trace_heat, J] using eq

theorem tangent_read {mid : Field M → ℝ≥0∞} {ν : ℝ}
    (N : NativeInputs M C mid ν) (a : S) (ha : a ∈ admitted M C) (h : S) :
    C.read (C.tangent a h) = h := by
  apply C.inclInjective
  rw [← C.traceCalibrated, N.tangentCalibrated a ha]
  exact trace_response M C N a ha (C.incl h)

/-- The smooth tangent isomorphism in the compatible Fréchet topology. -/
def tangentEquiv {mid : Field M → ℝ≥0∞} {ν : ℝ}
    (N : NativeInputs M C mid ν) (a : S) (ha : a ∈ admitted M C) :
    S ≃L[ℝ] (C.tangent a).range where
  toFun h := ⟨C.tangent a h, ⟨h, rfl⟩⟩
  invFun z := C.read z.1
  left_inv := tangent_read M C N a ha
  right_inv z := by
    obtain ⟨h, hh⟩ := z.property
    have hz : C.tangent a h = z.1 := hh
    apply Subtype.ext
    change C.tangent a (C.read z.1) = z.1
    calc
      C.tangent a (C.read z.1) = C.tangent a (C.read (C.tangent a h)) :=
        congrArg (fun w : Z => C.tangent a (C.read w)) hz.symm
      _ = C.tangent a h :=
        congrArg (fun b : S => C.tangent a b) (tangent_read M C N a ha h)
      _ = z.1 := hz
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  continuous_toFun := (C.tangent a).continuous.subtype_mk _
  continuous_invFun := C.read.continuous.comp continuous_subtype_val

/-- Actual transported Lie identity and graph metric from M5.3. -/
theorem local_lie_metric {mid : Field M → ℝ≥0∞} {ν : ℝ}
    (N : NativeInputs M C mid ν) :
    M5_3.conclusion (M5_3.smoothContext C.stokes (admitted M C) C.incl (J M C)) :=
  M5_3.ofSmoothTangent C.stokes (admitted M C) C.incl C.inclInjective
    (J M C) (trace_response M C N) N.responseContinuous

/-- The completion of the smooth tangent image is the closed critical
response range, with a continuous exact trace. This is native M6.2. -/
theorem tangent_completion {mid : Field M → ℝ≥0∞} {ν : ℝ}
    (N : NativeInputs M C mid ν) (a : S) (ha : a ∈ admitted M C) :
    closure (J M C a '' range C.incl) = range (J M C a) ∧
      IsClosed (range (J M C a)) := by
  have h := M6_2.ofStokesResponse C.stokes (C.view (C.solution a))
    (C.response a) (N.responseRight a ha) (range C.incl) N.denseCore
  exact ⟨h.1.2.1, h.2.1⟩

def ArchitectureAt (charge mid : Field M → ℝ≥0∞) (D ν : ℝ) : Prop :=
  (∃ e : X ≃L[ℝ] GlobalTarget H F, ∀ u, ‖e u‖ = ‖u‖) ∧
  (∀ n k : ℕ,
    let s := sectionSet M (datum M C) charge mid D ν n k
    ∃ e : s ≃ₜ (C.solution '' s),
      (∀ a : s, (e a).1 = C.solution a.1) ∧
      (∀ z : C.solution '' s, (e.symm z).1 = C.read z.1) ∧
      ∀ z : Z, z ∈ C.solution '' s ↔ ∃ a ∈ s, GraphHit M C a (C.view z)) ∧
  M5_3.conclusion (M5_3.smoothContext C.stokes (admitted M C) C.incl (J M C)) ∧
  ∀ a ∈ admitted M C,
    ∃ e : S ≃L[ℝ] (C.tangent a).range,
      (∀ h : S, (e h).1 = C.tangent a h) ∧
      (∀ z : (C.tangent a).range, e.symm z = C.read z.1) ∧
      (Continuous (fun p : (C.tangent a).range × (C.tangent a).range =>
        e ⁅e.symm p.1,e.symm p.2⁆)) ∧
      closure (J M C a '' range C.incl) = range (J M C a) ∧ IsClosed (range (J M C a))

theorem GGH_ARCHITECTURE_OF_NATIVE_INPUTS
    {charge mid : Field M → ℝ≥0∞} {D ν : ℝ}
    (restart : HilbertRestartInputs M charge mid D ν)
    (N : NativeInputs M C mid ν) : ArchitectureAt M C charge mid D ν := by
  refine ⟨⟨C.stokes.stokes, C.stokes.stokes_norm⟩, ?_, local_lie_metric M C N, ?_⟩
  · intro n k
    have hs := section_admitted M C restart N n k
    let e := imageHomeomorph C.solution C.read _ (N.chartContinuous.mono hs)
      C.read.continuous (fun a ha => chart_read M C N (hs ha))
    exact ⟨e, fun _ => rfl, fun _ => rfl, solution_image_iff M C N _ hs⟩
  · intro a ha
    obtain ⟨hcl, hclosed⟩ := tangent_completion M C N a ha
    let e := tangentEquiv M C N a ha
    have hl := M5_3.smoothAdjointTransport e.toHomeomorph N.bracketContinuous
    exact ⟨e, fun _ => rfl, fun _ => rfl, hl.1, hcl, hclosed⟩

/-- MMSM with the soundness and the two null exception classes, measured
under the same fixed law on S. -/
def FrontierAt [MeasurableSpace S] (μ : Measure S) (ν : ℝ) : Prop :=
  MeasurableSet (admitted M C) ∧ admitted M C ⊆ regular M C ν ∧
    μ (admitted M C) = 1 ∧ μ (regular M C ν)ᶜ = 0 ∧
    μ (regular M C ν \ admitted M C) = 0

theorem frontier_of_sections [MeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ]
    {charge mid : Field M → ℝ≥0∞} {D ν : ℝ}
    (qf : HilbertConclusion M charge mid D ν)
    (restart : HilbertRestartInputs M charge mid D ν)
    (N : NativeInputs M C mid ν)
    (admissible : ∀ a : S, Admissible M (datum M C a))
    (hA : MeasurableSet (admitted M C))
    (hS : ∀ n k, MeasurableSet (sectionSet M (datum M C) charge mid D ν n k))
    (prefixControl : ∀ᵐ a ∂μ, ∀ n : ℕ, ∃ p : LHPath M ν (datum M C a),
      action M mid ν p.1 (Icc 0 (horizon n)) < ⊤) :
    ArchitectureAt M C charge mid D ν ∧ FrontierAt M C μ ν := by
  have hsub : sectionUnion M (datum M C) charge mid D ν ⊆ admitted M C := by
    intro a ha
    obtain ⟨n, hn⟩ := mem_iUnion.mp ha
    obtain ⟨k, hk⟩ := mem_iUnion.mp hn
    exact section_admitted M C restart N n k hk
  have hmass := section_mass_one M μ (datum M C) charge mid D ν
    qf admissible hS prefixControl
  have hfull : μ (admitted M C) = 1 := by
    apply le_antisymm prob_le_one
    calc
      1 = μ (sectionUnion M (datum M C) charge mid D ν) := hmass.symm
      _ ≤ μ (admitted M C) := measure_mono hsub
  have sound := admitted_sound M C N
  have hnull : μ (admitted M C)ᶜ = 0 := (prob_compl_eq_zero_iff hA).2 hfull
  refine ⟨GGH_ARCHITECTURE_OF_NATIVE_INPUTS M C restart N,
    hA, sound, hfull, ?_, ?_⟩
  · exact measure_mono_null (fun a ha hmem => ha (sound hmem)) hnull
  · exact measure_mono_null (fun _ ha => ha.2) hnull

/-- Pointwise rather than almost-sure prefix control yields the constructive
conjecture on the same calibrated native model. -/
theorem constructive_of_pointwise_prefix
    {charge mid : Field M → ℝ≥0∞} {D ν : ℝ}
    (qf : HilbertConclusion M charge mid D ν)
    (restart : HilbertRestartInputs M charge mid D ν)
    (N : NativeInputs M C mid ν)
    (admissible : ∀ a : S, Admissible M (datum M C a))
    (prefixControl : ∀ a : S, ∀ n : ℕ, ∃ p : LHPath M ν (datum M C a),
      action M mid ν p.1 (Icc 0 (horizon n)) < ⊤) :
    admitted M C = univ := by
  apply Set.eq_univ_of_forall
  intro a
  have h := mem_sectionUnion_of_prefix M (datum M C) charge mid D ν qf
    (admissible a) (prefixControl a)
  obtain ⟨n, hn⟩ := mem_iUnion.mp h
  obtain ⟨k, hk⟩ := mem_iUnion.mp hn
  exact section_admitted M C restart N n k hk

end Geometry

inductive Domain where
  | torus
  | wholeSpace

def Carrier (d : ℕ) : Domain → Type
  | .torus => UnitAddTorus (Fin d)
  | .wholeSpace => Vec d

instance carrierMeasurable (d : ℕ) (Ω : Domain) : MeasurableSpace (Carrier d Ω) := by
  cases Ω <;> dsimp [Carrier] <;> infer_instance

instance carrierTopological (d : ℕ) (Ω : Domain) : TopologicalSpace (Carrier d Ω) := by
  cases Ω <;> dsimp [Carrier] <;> infer_instance

def model (d : ℕ) (Ω : Domain) : Space d (Carrier d Ω) := by
  cases Ω
  · exact periodic d
  · exact euclidean d

def charge (d : ℕ) (Ω : Domain) : Field (model d Ω) → ℝ≥0∞ := by
  cases Ω
  · exact torusSq d (d-2)
  · exact wholeSq d (d-2)

def midpoint (d : ℕ) (Ω : Domain) : Field (model d Ω) → ℝ≥0∞ := by
  cases Ω
  · exact torusSq d (d-1)
  · exact wholeSq d (d-1)

/-- Conditional all-dimensional/all-domain receiving endpoint. At each
dimension and domain use the fixed prescribed smooth data law μ, not a
viscosity-dependent law. All physical/model calibration is explicit.
Positive-dimensional Euclidean infrared control belongs to NativeInputs
and the native Stokes realization. -/
theorem MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS_CONDITIONAL
    (d : ℕ) (hd : 2 ≤ d) (Ω : Domain)
    {S H X F Z : Type*}
    [TopologicalSpace S] [MeasurableSpace S] [LieRing S] [Module ℝ S]
    [TopologicalSpace Z] [AddCommGroup Z] [Module ℝ Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (μ : Measure S) [IsProbabilityMeasure μ] (D : ℝ) (hD : 0 < D)
    (physicalDatum : S → Field (model d Ω))
    (physicalInjective : Function.Injective physicalDatum)
    (C : ℝ → NativeModel (model d Ω) (S:=S) (H:=H) (X:=X) (F:=F) (Z:=Z))
    (sameData : ∀ ν : ℝ, 0 < ν → datum (model d Ω) (C ν) = physicalDatum)
    (existsPath : ∀ ν : ℝ, 0 < ν → WeakExistence (model d Ω) ν)
    (admission : ∀ ν : ℝ, 0 < ν → HilbertAdmission (model d Ω) (charge d Ω) D ν)
    (restart : ∀ ν : ℝ, 0 < ν →
      HilbertRestartInputs (model d Ω) (charge d Ω) (midpoint d Ω) D ν)
    (native : ∀ ν : ℝ, 0 < ν → NativeInputs (model d Ω) (C ν) (midpoint d Ω) ν)
    (admissible : ∀ a : S, Admissible (model d Ω) (physicalDatum a))
    (hA : ∀ ν : ℝ, 0 < ν → MeasurableSet (admitted (model d Ω) (C ν)))
    (hS : ∀ ν : ℝ, 0 < ν → ∀ n k : ℕ, MeasurableSet
      (sectionSet (model d Ω) physicalDatum (charge d Ω) (midpoint d Ω) D ν n k))
    (prefixControl : ∀ ν : ℝ, 0 < ν → ∀ᵐ a ∂μ, ∀ n : ℕ,
      ∃ p : LHPath (model d Ω) ν (physicalDatum a),
        action (model d Ω) (midpoint d Ω) ν p.1 (Icc 0 (horizon n)) < ⊤) :
    ∀ ν : ℝ, 0 < ν →
      ArchitectureAt (model d Ω) (C ν) (charge d Ω) (midpoint d Ω) D ν ∧
        FrontierAt (model d Ω) (C ν) μ ν := by
  intro ν hν
  have qf := hilbertConclusion_of_admission (model d Ω) (charge d Ω) (midpoint d Ω)
    D ν (existsPath ν hν) (admission ν hν) (restart ν hν)
  have dataOK : ∀ a : S, Admissible (model d Ω) (datum (model d Ω) (C ν) a) := by
    rw [sameData ν hν]
    exact admissible
  have sectionsOK := hS ν hν
  have prefixOK := prefixControl ν hν
  rw [← sameData ν hν] at sectionsOK prefixOK
  exact frontier_of_sections (model d Ω) (C ν) μ qf (restart ν hν)
    (native ν hν) dataOK (hA ν hν) sectionsOK prefixOK

#check @QFB_GGH_DIMENSIONAL_EXTENSION
#check @QFA_GGH_DIMENSIONAL_EXTENSION
#check @GGH_ARCHITECTURE_OF_NATIVE_INPUTS
#check @MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS_CONDITIONAL
#check @constructive_of_pointwise_prefix

end
end AttackOnStokes.Bridges.DimensionalGGHMMSM
