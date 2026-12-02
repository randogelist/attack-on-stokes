import Mathlib.Analysis.Calculus.SmoothSeries
import AHVRDiagonalResolvent
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Shifted diagonal resolvents and their relative products. Every index is an
occurrence, so multiplicities are retained by the sums and products. -/

namespace AHVR

open Set Filter
open scoped ENNReal Topology

theorem diagonalFactor_hasProd {ι : Type*} {γ : ι → ℝ}
    (hγ : Summable fun i => (1 : ℝ) / (1 + (γ i) ^ 2)) (τ : ℝ)
    {a : ℝ} (ha : 0 < a) :
    HasProd (fun i => diagonalFactor (γ i) τ a) (diagonalProduct γ τ a) := by
  rw [diagonalProduct_eq_exp hγ τ ha]
  exact Real.hasProd_of_hasSum_log (fun i => diagonalFactor_pos (γ i) τ ha)
    (diagonalLog_summable hγ τ a).hasSum

theorem diagonalProduct_one {ι : Type*} (γ : ι → ℝ) (τ : ℝ) :
    diagonalProduct γ τ 1 = 1 := by
  simp [diagonalProduct, diagonalFactor_eq]

private theorem hasDerivAt_log_factor (x τ : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t => Real.log (diagonalFactor x τ t))
      (2 * y * resolventWeight x τ y) y := by
  have hd : HasDerivAt (fun t : ℝ => (x - τ) ^ 2 + t ^ 2) (2 * y) y := by
    have h := ((hasDerivAt_id y).fun_pow 2).const_add ((x - τ) ^ 2)
    simpa using h
  have hden : (x - τ) ^ 2 + 1 ≠ 0 := by positivity
  have hnum : (x - τ) ^ 2 + y ^ 2 ≠ 0 := by positivity
  have h := (hd.div_const ((x - τ) ^ 2 + 1)).log (diagonalFactor_pos x τ hy).ne'
  have hval : 2 * y * resolventWeight x τ y =
      (2 * y / ((x - τ) ^ 2 + 1)) / diagonalFactor x τ y := by
    unfold resolventWeight diagonalFactor
    field_simp [hden, hnum] <;> ring
  rw [hval]
  exact h

/-- The normalized diagonal product satisfies the resolvent-trace ODE on
the positive real axis. Local uniform domination justifies differentiation. -/
theorem diagonalProduct_hasDerivAt {ι : Type*} {γ : ι → ℝ}
    (hγ : Summable fun i => (1 : ℝ) / (1 + (γ i) ^ 2)) (τ : ℝ)
    {a : ℝ} (ha : 0 < a) : HasDerivAt (diagonalProduct γ τ)
      (diagonalProduct γ τ a * (2 * a * resolventTrace γ τ a)) a := by
  have hh : 0 < a / 2 := by linarith
  have haI : a ∈ Set.Ioo (a / 2) (2 * a) := ⟨by linarith, by linarith⟩
  have hb i (y : ℝ) (hy : y ∈ Set.Ioo (a / 2) (2 * a)) :
      ‖2 * y * resolventWeight (γ i) τ y‖ ≤ 4 * a * resolventWeight (γ i) τ (a / 2) := by
    have hy0 := hh.trans hy.1
    have hw : resolventWeight (γ i) τ y ≤ resolventWeight (γ i) τ (a / 2) :=
      one_div_le_one_div_of_le (show 0 < (γ i - τ) ^ 2 + (a / 2) ^ 2 by positivity)
        (add_le_add (le_refl _) ((sq_le_sq₀ hh.le hy0.le).2 hy.1.le))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (show 0 ≤ 2 * y by positivity)
      (resolventWeight_pos (γ i) τ hy0).le)]
    exact mul_le_mul (by linarith [hy.2]) hw (resolventWeight_pos (γ i) τ hy0).le
      (by positivity)
  have hs := hasDerivAt_tsum_of_isPreconnected
    (g := fun i y => Real.log (diagonalFactor (γ i) τ y))
    (g' := fun i y => 2 * y * resolventWeight (γ i) τ y)
    ((resolventWeight_summable hγ τ hh).mul_left (4 * a))
    isOpen_Ioo isPreconnected_Ioo
    (fun i y hy => hasDerivAt_log_factor (γ i) τ (hh.trans hy.1)) hb
    haI (diagonalLog_summable hγ τ a) haI
  have hd := hs.exp
  rw [tsum_mul_left, ← diagonalProduct_eq_exp hγ τ ha] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ha] with t ht
  exact diagonalProduct_eq_exp hγ τ ht

theorem resolventGram_isPositive {ι : Type*} (γ : ι → ℝ) (τ : ℝ)
    {a : ℝ} (ha : 0 < a) : (resolventGram γ τ ha).IsPositive :=
  ContinuousLinearMap.isPositive_adjoint_comp_self _

/-- The actual positive Gram operator has finite diagonal trace in the
canonical Hilbert basis. -/
theorem resolventGram_diagonal_hasSum {ι : Type*} [DecidableEq ι] {γ : ι → ℝ}
    (hγ : Summable fun i => (1 : ℝ) / (1 + (γ i) ^ 2)) (τ : ℝ)
    {a : ℝ} (ha : 0 < a) :
    HasSum (fun i => RCLike.re (inner ℂ (lp.single 2 i 1 : OccurrenceSpace ι)
        (resolventGram γ τ ha (lp.single 2 i 1)))) (resolventTrace γ τ a) := by
  simpa only [resolventGram, ← ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right]
    using diagonalResolvent_columns_hasSum hγ τ ha

/-- The positive Gram resolvent multiplies every coordinate by the real
Poisson denominator inverse. -/
theorem resolventGram_apply {ι : Type*} (γ : ι → ℝ) (τ : ℝ) {a : ℝ}
    (ha : 0 < a) (v : OccurrenceSpace ι) (i : ι) :
    resolventGram γ τ ha v i = (resolventWeight (γ i) τ a : ℂ) * v i := by
  classical
  have h : inner ℂ (lp.single 2 i 1 : OccurrenceSpace ι) (resolventGram γ τ ha v) =
      inner ℂ (diagonalResolvent γ τ ha (lp.single 2 i 1)) (diagonalResolvent γ τ ha v) := by
    simpa only [resolventGram, ContinuousLinearMap.comp_apply] using
      (ContinuousLinearMap.adjoint_inner_right (diagonalResolvent γ τ ha)
        (lp.single 2 i 1 : OccurrenceSpace ι) (diagonalResolvent γ τ ha v))
  simp only [diagonalResolvent_single, lp.inner_single_left, diagonalResolvent_apply,
    RCLike.inner_apply', map_one, one_mul] at h
  rw [← mul_assoc, ← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm,
    norm_resolventEntry_sq] at h
  exact h

/-- At the reference point the Gram resolvent has eigenvalues
`1 / (1 + γᵢ²)` on the canonical basis. -/
theorem referenceGram_apply {ι : Type*} (γ : ι → ℝ) (v : OccurrenceSpace ι) (i : ι) :
    resolventGram γ 0 zero_lt_one v i = (((1 : ℝ) / (1 + (γ i) ^ 2)) : ℂ) * v i := by
  rw [resolventGram_apply]
  simp [resolventWeight, add_comm]

/-- The finite relative determinants taken over arbitrary finite sets of
occurrences converge to the normalized infinite determinant. -/
theorem finiteDeterminants_tendsto {ι : Type*} [DecidableEq ι] {γ : ι → ℝ}
    (hγ : Summable fun i => (1 : ℝ) / (1 + (γ i) ^ 2)) (τ : ℝ)
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun s : Finset ι => (Matrix.diagonal (fun i : s =>
      1 + (a ^ 2 - 1) * resolventWeight (γ i) τ 1)).det)
      atTop (𝓝 (diagonalProduct γ τ a)) := by
  have hfinite (s : Finset ι) : (Matrix.diagonal (fun i : s =>
      1 + (a ^ 2 - 1) * resolventWeight (γ i) τ 1)).det =
      ∏ i ∈ s, diagonalFactor (γ i) τ a := by
    simpa only [Matrix.det_diagonal, diagonalFactor_eq] using
      (Finset.prod_coe_sort (s := s) (f := fun i : ι => diagonalFactor (γ i) τ a))
  simp_rw [hfinite]
  exact diagonalFactor_hasProd hγ τ ha

end AHVR
