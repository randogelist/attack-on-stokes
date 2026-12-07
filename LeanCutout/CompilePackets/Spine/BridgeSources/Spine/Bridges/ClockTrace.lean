import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SimpRw
import Mathlib.Tactic.SplitIfs

namespace AttackOnStokes.Bridges.ClockTrace

open MeasureTheory InnerProductSpace Set Filter
open scoped InnerProductSpace BigOperators Classical

variable {α H : Type*} [MeasurableSpace α] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {μ : Measure α}

noncomputable def direction (x : H) : H := ‖x‖⁻¹ • x

omit [CompleteSpace H] in
theorem direction_norm (x : H) : ‖direction x‖ = if x = 0 then 0 else 1 := by
  by_cases hx : x = 0
  · simp [hx,direction]
  · simp [direction, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      hx, norm_ne_zero_iff.mpr hx]

noncomputable def projector (x : H) : H →L[ℝ] H := rankOne ℝ (direction x) (direction x)

noncomputable def density (u : α → H) (w : α → ℝ) (t : α) : H →L[ℝ] H := w t • projector (u t)

noncomputable def operatorMass (u : α → H) (w : α → ℝ) (μ : Measure α) (B : Set α) :
    H →L[ℝ] H := ∫ t in B, density u w t ∂μ

omit [CompleteSpace H] in
theorem stronglyMeasurable_projector {u : α → H} (hu : StronglyMeasurable u) :
    StronglyMeasurable (fun t => projector (u t)) := by
  have he : StronglyMeasurable (fun t => direction (u t)) := hu.norm.measurable.inv.stronglyMeasurable.smul hu
  have h : Continuous (fun x : H => rankOne ℝ x x) := (rankOne ℝ : H →L[ℝ] H →L[ℝ] H →L[ℝ] H).continuous.clm_apply continuous_id
  exact h.comp_stronglyMeasurable he

omit [CompleteSpace H] in
theorem integrable_density {u : α → H} {w : α → ℝ} (hu : StronglyMeasurable u)
    (hw : Integrable w μ) :
    Integrable (density u w) μ := by
  apply hw.norm.mono' (hw.1.smul (stronglyMeasurable_projector hu).aestronglyMeasurable)
  filter_upwards with t
  change ‖w t • projector (u t)‖ ≤ ‖w t‖
  simp only [projector,norm_smul,norm_rankOne,direction_norm]
  split <;> simp

/-- All operator entries are actual integrals in the bounded-operator space;
the trace-class test below uses every vector of any countable Hilbert basis. -/
theorem mass_entry {u : α → H} {w : α → ℝ} (hu : StronglyMeasurable u)
    (hw : Integrable w μ) (B : Set α) (x y : H) :
    ⟪x, operatorMass u w μ B y⟫_ℝ =
      ∫ t in B, w t * (⟪direction (u t), x⟫_ℝ * ⟪direction (u t), y⟫_ℝ) ∂μ := by
  let L := (innerSL ℝ x).comp (ContinuousLinearMap.apply ℝ H y)
  have he := L.integral_comp_comm (integrable_density hu hw).integrableOn (μ := μ.restrict B)
  change L (∫ t in B, density u w t ∂μ) = _
  rw [← he]
  apply integral_congr_ae
  filter_upwards with t
  dsimp [L,density,projector]
  simp only [smul_apply, rankOne_apply, real_inner_smul_right, real_inner_comm x (direction (u t))]
  ring

theorem positive_mass {u : α → H} {w : α → ℝ} (hu : StronglyMeasurable u)
    (hw : Integrable w μ) (hn : ∀ t, 0 ≤ w t) (B : Set α) :
    (operatorMass u w μ B).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  constructor
  · intro x y
    change ⟪operatorMass u w μ B x, y⟫_ℝ = ⟪x, operatorMass u w μ B y⟫_ℝ
    rw [real_inner_comm y _, mass_entry hu hw B, mass_entry hu hw B]
    apply integral_congr_ae
    filter_upwards with t
    ring
  · intro x
    change 0 ≤ ⟪operatorMass u w μ B x, x⟫_ℝ
    rw [real_inner_comm x _, mass_entry hu hw B]
    exact integral_nonneg (fun t => mul_nonneg (hn t) (mul_self_nonneg _))

/-- The diagonal series for a positive trace-class operator; for each
constructed mass this is proved on every countable Hilbert basis. -/
theorem mass_hasTrace {ι : Type*} [Countable ι] (b : HilbertBasis ι ℝ H)
    {u : α → H} {w : α → ℝ} (hu : StronglyMeasurable u) (hw : Integrable w μ)
    (hn : ∀ t, 0 ≤ w t) (zero : ∀ t, u t = 0 → w t = 0) (B : Set α) :
    HasSum (fun i => ⟪b i, operatorMass u w μ B (b i)⟫_ℝ) (∫ t in B, w t ∂μ) := by
  let e := fun t => direction (u t)
  let d := fun i t => w t * (⟪e t,b i⟫_ℝ * ⟪e t,b i⟫_ℝ)
  have hd (t) : HasSum (fun i => d i t) (w t) := by
    have hh := (b.hasSum_inner_mul_inner (e t) (e t)).mul_left (w t)
    have heq : w t * ⟪e t,e t⟫_ℝ = w t := by
      rw [real_inner_self_eq_norm_sq, show ‖e t‖ = _ from direction_norm (u t)]
      split_ifs with h
      · simp [zero t h]
      · simp
    rw [heq] at hh
    have eq : (fun i => d i t) = (fun i => w t * (⟪e t, b i⟫_ℝ * ⟪b i,e t⟫_ℝ)) := by
      funext i; simp only [d, real_inner_comm (e t) (b i)]
    rw [eq]; exact hh
  have hn' (i t) : 0 ≤ d i t := mul_nonneg (hn t) (mul_self_nonneg _)
  have em : StronglyMeasurable e := hu.norm.measurable.inv.stronglyMeasurable.smul hu
  have hdm (i) : AEStronglyMeasurable (d i) (μ.restrict B) := by
    have h := ((continuous_id.inner continuous_const : Continuous (fun x : H => ⟪x,b i⟫_ℝ)).comp_stronglyMeasurable em).aestronglyMeasurable (μ := μ.restrict B)
    exact (hw.integrableOn (s := B)).1.mul (h.mul h)
  have hsum := hasSum_integral_of_dominated_convergence d hdm
    (fun i => ae_of_all _ (fun t => le_of_eq (Real.norm_of_nonneg (hn' i t))))
    (ae_of_all _ fun t => (hd t).summable)
    (show Integrable (fun t => ∑' i, d i t) (μ.restrict B) from hw.integrableOn.congr
      (ae_of_all _ fun t => (hd t).tsum_eq.symm))
    (ae_of_all _ hd)
  simpa only [mass_entry hu hw B] using hsum

/-- For a positive operator its trace norm is the sum of its diagonal in
any Hilbert basis. Only positive operators and remainders occur here. -/
noncomputable def positiveTraceNorm {ι : Type*} (b : HilbertBasis ι ℝ H) (A : H →L[ℝ] H) : ℝ :=
  ∑' i, ⟪b i, A (b i)⟫_ℝ

/-- Countable additivity holds in trace norm: every finite-sum remainder
is positive trace class, and its full Hilbert-basis trace tends to zero. -/
theorem traceNormAdditivity {ι : Type*} [Countable ι] (b : HilbertBasis ι ℝ H)
    {u : α → H} {w : α → ℝ} (hu : StronglyMeasurable u) (hw : Integrable w μ)
    (hn : ∀ t, 0 ≤ w t) (zero : ∀ t, u t = 0 → w t = 0)
    (B : ℕ → Set α) (hm : ∀ n, MeasurableSet (B n)) (hd : Pairwise (fun i j => Disjoint (B i) (B j))) :
    let A := operatorMass u w μ (⋃ n, B n)
    let pieces := fun n => operatorMass u w μ (B n)
    HasSum pieces A ∧
      (∀ J : Finset ℕ, (A - ∑ n ∈ J, pieces n).IsPositive ∧
        HasSum (fun i => ⟪b i, (A - ∑ n ∈ J, pieces n) (b i)⟫_ℝ)
          ((∫ t in ⋃ n, B n, w t ∂μ) - ∑ n ∈ J, ∫ t in B n, w t ∂μ)) ∧
      Tendsto (fun J : Finset ℕ => positiveTraceNorm b (A - ∑ n ∈ J, pieces n)) atTop (nhds 0) := by
  let U := ⋃ n, B n
  let P := operatorMass u w μ
  have int := integrable_density hu hw
  have remn (J : Finset ℕ) :
      (P U - ∑ n ∈ J, P (B n)).IsPositive ∧
        HasSum (fun i => ⟪b i, (P U - ∑ n ∈ J, P (B n)) (b i)⟫_ℝ)
          ((∫ t in U, w t ∂μ) - ∑ n ∈ J, ∫ t in B n, w t ∂μ) := by
    let V := ⋃ n ∈ J, B n
    have mV : MeasurableSet V := MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => hm n
    have hsub : V ⊆ U := by
      intro t h
      simp only [V, U, mem_iUnion] at h ⊢
      obtain ⟨n,_,h⟩ := h; exact ⟨n,h⟩
    have eq1 : P U - ∑ n ∈ J, P (B n) = P (U \ V) := by
      change (∫ t in U, density u w t ∂μ) - ∑ n ∈ J, (∫ t in B n, density u w t ∂μ) = _
      rw [← integral_biUnion_finset J (fun n _ => hm n) (hd.set_pairwise _) (fun _ _ => int.integrableOn)]
      exact (setIntegral_sdiff mV int.integrableOn hsub).symm
    rw [eq1]
    refine ⟨positive_mass hu hw hn _, ?_⟩
    rw [← integral_biUnion_finset J (fun n _ => hm n) (hd.set_pairwise _) (fun _ _ => hw.integrableOn)]
    rw [← setIntegral_sdiff mV hw.integrableOn hsub]
    exact mass_hasTrace b hu hw hn zero _
  refine ⟨hasSum_integral_iUnion hm hd int.integrableOn, remn, ?_⟩
  have approx := hasSum_integral_iUnion hm hd (hw.integrableOn (s := U))
  change Tendsto (fun J : Finset ℕ => positiveTraceNorm b (P U - ∑ n ∈ J, P (B n))) atTop (nhds 0)
  have he (J : Finset ℕ) := (remn J).2.tsum_eq
  simp_rw [positiveTraceNorm, he]
  simpa [U, SummationFilter.unconditional] using ((tendsto_const_nhds (x := ∫ t in U, w t ∂μ)).sub approx)

end AttackOnStokes.Bridges.ClockTrace
