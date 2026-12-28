import MMSMPhysical.TotalAction.Compact.Spine.Assembly
import MMSMPhysical.TotalAction.Transport.Spine.Sources

/-! Native periodic branch. Use a larger classical interval to include T. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace BigOperators ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

set_option backward.isDefEq.respectTransparency false
open BTierLeanTreeMirror MMSMQuantumExclusion ModifiedNSE
open BTierLeanTreeMirror.QUANTUM_EXCLUSION
open scoped ContDiff

namespace MMSMPhysical.TotalAction.Realize.R05.Compact
open Native CXCore

namespace Cell

open Periodic
variable {d : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def lap (v : Physical.Field d) : Physical.Field d :=
  fun x => WithLp.toLp 2 (fun i => ∑ j, coordinateDerivative (fun y =>
    coordinateDerivative (fun z => v z i) j y) j x)

def adv (v : Physical.Field d) : Physical.Field d :=
  fun x => WithLp.toLp 2 (fun i => ∑ j, v x j *
    coordinateDerivative (fun y => v y i) j x)

def grad (p : Torus d → ℝ) : Physical.Field d :=
  fun x => WithLp.toLp 2 (fun i => coordinateDerivative p i x)

def dt (v : Physical.Velocity d) (t : ℝ) : Physical.Field d :=
  fun x => WithLp.toLp 2 (fun i => derivWithin (fun s : ℝ => v s x i) (Ici 0) t)

theorem vector_equation {ν t : ℝ} {v : Physical.Velocity d} {p : Periodic.Pressure d}
    (h : EquationAt ν v p t) :
    dt v t = ν • lap (v t) - adv (v t) - grad (p t) := by
  funext x
  ext i
  change derivWithin (fun s : ℝ => v s x i) (Ici 0) t =
    ν * (∑ j, coordinateDerivative (fun y =>
      coordinateDerivative (fun z => v t z i) j y) j x) -
      (∑ j, v t x j * coordinateDerivative (fun y => v t y i) j x) -
      coordinateDerivative (p t) i x
  linarith only [h x i]

def energy (j : ℕ) (f : Physical.Field d) : ℝ :=
  (∫⁻ x, ENNReal.ofReal (‖(lap^[j]) f x‖ ^ 2)).toReal

def Smooth (v : Physical.Velocity d) (U : ℝ) : Prop :=
  ContDiffOn ℝ ∞ (fun z : ℝ × Space d => v z.1 (quotientPoint z.2))
    (Ico 0 U ×ˢ (univ : Set (Space d)))

/-- Spatial analysis and classical jet facts for arbitrary smooth lifts. -/
structure LocalData (d : ℕ) (D : Model H) where
  chart : Chart D (@lap d) (@adv d) (@grad d)
  vel : ∀ (v : Physical.Velocity d) U, Smooth v U → ∀ t ∈ Ico (0 : ℝ) U,
    (∀ x, divergence (v t) x = 0) → (∫ x, v t x) = 0 → chart.vel (v t)
  pres : ∀ (p : Periodic.Pressure d) (U : ℝ),
    ContDiffOn ℝ ∞ (fun z : ℝ × Space d => p z.1 (quotientPoint z.2))
      (Ico 0 U ×ˢ (univ : Set (Space d))) → ∀ t ∈ Ico (0 : ℝ) U, chart.pres (p t)
  localJet : ∀ (v : Physical.Velocity d) U, Smooth v U →
    ∀ T < U, 0 < T → ∀ φ ∈ D.test, (chart.probe φ).Regular v (dt v) T
  jetCont : ∀ (v : Physical.Velocity d) U, Smooth v U →
    ∀ m : ℕ, ContinuousOn (fun t => energy m (v t)) (Ico 0 U)
  parseval : ∀ f, chart.vel f → ∀ m : ℕ,
    D.spec.moment (4*m) (chart.lift f) = energy m f

structure Analysis (d : ℕ) (D : Model H) extends LocalData d D where
  series : ∀ f, chart.vel f →
    HasSum (fun k : Mode d => if k = 0 then (0 : ℝ) else
      ∑ j : Fin d, frequencyWeight k * Complex.normSq (Physical.coeff f k j))
      (D.spec.moment (d-1) (chart.lift f))

theorem fill (c : Calculus H) (f : H) (m : ℕ) :
    c.moment m f ≤ c.moment 0 f + c.moment (4*m) f := by
  unfold Calculus.moment
  rw [← integral_add (c.integrable 0 f) (c.integrable (4*m) f)]
  apply integral_mono (c.integrable m f) ((c.integrable 0 f).add' (c.integrable (4*m) f))
  intro r
  change |r| ^ m ≤ |r| ^ 0 + |r| ^ (4*m)
  rw [pow_zero]
  rcases le_total |r| 1 with h | h
  · exact (pow_le_one₀ (abs_nonneg _) h).trans (le_add_of_nonneg_right (by positivity))
  · exact (pow_le_pow_right₀ h (show m ≤ 4*m by omega)).trans
      (le_add_of_nonneg_left zero_le_one)

variable {D : Model H}

theorem Analysis.uniform (a : Analysis d D) {U T : ℝ} {v : Physical.Velocity d}
    (h : Smooth v U) (hu : T < U)
    (hv : ∀ t ∈ Icc (0 : ℝ) T, a.chart.vel (v t)) :
    BoundedMoments D.spec (fun t => a.chart.lift (v t)) T := by
  intro m
  have hc := ((a.jetCont v U h 0).add (a.jetCont v U h m)).mono
    (show Icc 0 T ⊆ Ico 0 U from fun _ ht => ⟨ht.1,ht.2.trans_lt hu⟩)
  obtain ⟨K,hK⟩ := isCompact_Icc.bddAbove_image hc
  refine ⟨max 0 K,le_max_left _ _,fun t ht => ?_⟩
  have h0 : D.spec.moment 0 (a.chart.lift (v t)) = energy 0 (v t) := by
    simpa only [Nat.mul_zero] using a.parseval (v t) (hv t ht) 0
  refine (fill D.spec _ m).trans ?_
  rw [h0,a.parseval (v t) (hv t ht) m]
  exact (hK ⟨t,ht,rfl⟩).trans (le_max_right _ _)

theorem path (i : MMSM.Case) (ν : MMSM.RealViscosity)
    (a : Data (i.1,.torus)) (b : Analysis i.1.val D) :
    PathOn D i.1.val ν.val (duration (i.1,.torus) ν a)
      (fun t => b.chart.lift ((pw.nativeFlows (i.1,.torus) ν).velocity a t))
      (kinetic (i.1,.torus) ν a) (chargeAt (i.1,.torus) ν a) := by
  let F := pw.nativeFlows (i.1,.torus) ν
  let v : Physical.Velocity i.1.val := F.velocity a
  let p : Periodic.Pressure i.1.val := F.pressure a
  intro T ht hl
  obtain ⟨U,_,hu,hU⟩ := ENNReal.lt_iff_exists_real_btwn.mp hl
  have htu : T < U := lt_of_not_ge fun h => hu.not_ge (ENNReal.ofReal_le_ofReal h)
  obtain ⟨hc,hs⟩ := torus_window i ν a T U ht.le htu hU
  have hv : ∀ t ∈ Icc (0 : ℝ) T, b.chart.vel (v t) :=
    fun t h => b.vel v U hc.smooth_velocity t ⟨h.1,h.2.trans_lt htu⟩
      (hs t h).2.1 (hs t h).2.2
  refine b.chart.readings v (dt v) p hv
    (fun t h => b.pres p U hc.smooth_pressure t ⟨h.1.le,h.2.trans htu⟩)
    (b.localJet v U hc.smooth_velocity T htu ht)
    (fun t h => vector_equation (hs t (Ioo_subset_Icc_self h)).1) ?_ ?_
    (b.uniform (v := v) (T := T) hc.smooth_velocity htu hv)
  · intro t h
    change energy 0 (v t) = D.spec.moment 0 (b.chart.lift (v t))
    simpa only [Nat.mul_zero] using (b.parseval _ (hv t h) 0).symm
  · intro t h
    exact (torus_sum i ν a t h.1 ((ENNReal.ofReal_le_ofReal h.2).trans_lt hl)).unique
      (b.series _ (hv t h))

end Cell
end MMSMPhysical.TotalAction.Realize.R05.Compact
end
