import MMSMPhysical.TotalAction.Compact.Spine.Assembly
import MMSMPhysical.TotalAction.Transport.Spine.Sources

/-! Native whole-space branch. Order-by-order estimates come directly
from the actual Evolution. No global bound on a pressure gradient. -/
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

namespace Euclid

open ModifiedNSE.Euclidean
variable {d : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def adv (f : Euclidean.Field d) : Euclidean.Field d := fun x => fderiv ℝ f x (f x)

def dt (v : Velocity d) (t : ℝ) : Euclidean.Field d :=
  fun x => derivWithin (fun s : ℝ => v s x) (Ici 0) t

theorem vector_equation {ν t : ℝ} {a : Datum d} {v : Velocity d} {p : Pressure d}
    {τ : ℝ≥0∞} (h : Euclidean.Evolution ν a v p τ) (ht : Active τ t) :
    dt v t = ν • laplacian (v t) - adv (v t) - gradient (p t) := by
  funext x
  change dt v t x = ν • laplacian (v t) x - adv (v t) x - gradient (p t) x
  rw [← h.equation t ht x]
  unfold dt adv
  abel

def Smooth (v : Velocity d) (τ : ℝ≥0∞) : Prop :=
  ContDiffOn ℝ ∞ (fun z : ℝ × Space d => v z.1 z.2) {z | Active τ z.1}

/-- Analytic identifications for smooth solenoidal slices with all
moments finite. The normalization is the native angular one. -/
structure LocalData (d : ℕ) (D : Model H) where
  chart : Chart D (@laplacian d) (@adv d) (@gradient d)
  vel : ∀ (v : Velocity d) τ, Smooth v τ → ∀ t, Active τ t →
    (∀ x, divergence (v t) x = 0) → FiniteSlice (v t) →
    (∀ m : ℕ, fieldMoment m (v t) < ⊤) → chart.vel (v t)
  pres : ∀ (p : Pressure d) (τ : ℝ≥0∞),
    ContDiffOn ℝ ∞ (fun z : ℝ × Space d => p z.1 z.2) {z | Active τ z.1} →
    ∀ t, Active τ t → chart.pres (p t)
  localJet : ∀ (v : Velocity d) τ, Smooth v τ →
    ∀ T : ℝ, 0 < T → ENNReal.ofReal T < τ →
      ∀ φ ∈ D.test, (chart.probe φ).Regular v (dt v) T
  parseval : ∀ f, chart.vel f → (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2)).toReal =
    D.spec.moment 0 (chart.lift f)

structure Analysis (d : ℕ) (D : Model H) extends LocalData d D where
  angular : ∀ f, chart.vel f → ∀ (h : FiniteSlice f) (j : ℕ),
    D.spec.moment j (chart.lift f) = (spectralMoment j (angularFourier f h)).toReal

variable {D : Model H}

theorem Analysis.moment (b : Analysis d D) (f : Euclidean.Field d)
    (hf : b.chart.vel f) (h : FiniteSlice f) (j : ℕ) :
    D.spec.moment j (b.chart.lift f) = (fieldMoment j f).toReal := by
  classical
  simpa only [fieldMoment, dif_pos h] using b.angular f hf h j

/-- All orders are bounded, also for active data of finite lifetime. -/
theorem native_bounds (i : MMSM.Case) (ν : MMSM.RealViscosity)
    (a : Data (i.1,.wholeSpace)) (j : ℕ) {T : ℝ} (ht : 0 ≤ T)
    (hl : ENNReal.ofReal T < duration (i.1,.wholeSpace) ν a) :
    let v := (pw.nativeFlows (i.1,.wholeSpace) ν).velocity a
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) T,
      fieldMoment j (v t) < ⊤ ∧ (fieldMoment j (v t)).toReal ≤ C := by
  obtain ⟨K,hK,hw⟩ :=
    ((pw.nativeFlows (i.1,.wholeSpace) ν).front a).1.toEvolution.sobolev_windows j T ht hl
  exact ⟨K.toReal, ENNReal.toReal_nonneg, fun t h =>
    ⟨(hw t h).trans_lt hK, ENNReal.toReal_mono hK.ne (hw t h)⟩⟩

theorem path (i : MMSM.Case) (ν : MMSM.RealViscosity)
    (a : Data (i.1,.wholeSpace)) (b : Analysis i.1.val D) :
    PathOn D i.1.val ν.val (duration (i.1,.wholeSpace) ν a)
      (fun t => b.chart.lift ((pw.nativeFlows (i.1,.wholeSpace) ν).velocity a t))
      (kinetic (i.1,.wholeSpace) ν a) (chargeAt (i.1,.wholeSpace) ν a) := by
  let F := pw.nativeFlows (i.1,.wholeSpace) ν
  let v : Velocity i.1.val := F.velocity a
  let p : Pressure i.1.val := F.pressure a
  let τ := duration (i.1,.wholeSpace) ν a
  have he := (F.front a).1.toEvolution
  intro T ht hl
  have live : ∀ t ∈ Icc (0 : ℝ) T, Active τ t :=
    fun t h => ⟨h.1,(ENNReal.ofReal_le_ofReal h.2).trans_lt hl⟩
  have hv : ∀ t ∈ Icc (0 : ℝ) T, b.chart.vel (v t) := by
    intro t h
    refine b.vel v τ he.velocity_smooth t (live t h) (he.solenoidal t (live t h))
      (he.finite_slices t (live t h)) ?_
    intro j
    obtain ⟨_,_,hw⟩ := native_bounds i ν a j ht.le hl
    exact (hw t h).1
  refine b.chart.readings v (dt v) p hv
    (fun t h => b.pres p τ he.pressure_smooth t (live t (Ioo_subset_Icc_self h)))
    (b.localJet v τ he.velocity_smooth T ht hl)
    (fun t h => vector_equation he (live t (Ioo_subset_Icc_self h))) ?_ ?_ ?_
  · exact fun t h => b.parseval _ (hv t h)
  · intro t h
    exact (b.moment _ (hv t h) (he.finite_slices t (live t h)) (i.1.val-1)).symm
  · intro j
    obtain ⟨C,hC,hw⟩ := native_bounds i ν a j ht.le hl
    refine ⟨C,hC,fun t h => ?_⟩
    exact (b.moment _ (hv t h) (he.finite_slices t (live t h)) j).le.trans (hw t h).2

end Euclid
end MMSMPhysical.TotalAction.Realize.R05.Compact
end
