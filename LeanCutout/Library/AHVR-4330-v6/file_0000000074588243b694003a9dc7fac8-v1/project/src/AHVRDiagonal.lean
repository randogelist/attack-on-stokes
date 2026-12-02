import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Shifted diagonal resolvents and their relative products. Every index is an
occurrence, so multiplicities are retained by the sums and products. -/

namespace AHVR

open Set Filter
open scoped ENNReal Topology

noncomputable def resolventWeight (x τ a : ℝ) : ℝ :=
  1 / ((x - τ) ^ 2 + a ^ 2)

theorem resolventWeight_pos (x τ : ℝ) {a : ℝ} (ha : 0 < a) :
    0 < resolventWeight x τ a := by
  unfold resolventWeight
  positivity

/-- Decay at the reference point implies summability at every shifted point. -/
theorem resolventWeight_summable {ι : Type*} {γ : ι → ℝ}
    (hγ : Summable fun i => (1 : ℝ) / (1 + (γ i) ^ 2)) (τ : ℝ)
    {a : ℝ} (ha : 0 < a) : Summable fun i => resolventWeight (γ i) τ a := by
  let C : ℝ := 2 + (1 + 2 * τ ^ 2) / a ^ 2
  have ha2 : 0 < a ^ 2 := by positivity
  have hc : 2 ≤ C := by
    have h : 0 ≤ (1 + 2 * τ ^ 2) / a ^ 2 := by positivity
    dsimp [C]
    linarith
  have hca : 1 + 2 * τ ^ 2 ≤ C * a ^ 2 := by
    dsimp [C]
    rw [add_mul, div_mul_cancel₀ _ ha2.ne']
    linarith
  refine Summable.of_nonneg_of_le (fun i => (resolventWeight_pos (γ i) τ ha).le)
    (fun i => ?_) (hγ.mul_left C)
  have hden : 1 + (γ i) ^ 2 ≤ C * ((γ i - τ) ^ 2 + a ^ 2) := calc
    1 + (γ i) ^ 2 ≤ 2 * (γ i - τ) ^ 2 + (1 + 2 * τ ^ 2) := by
      nlinarith [sq_nonneg (γ i - 2 * τ)]
    _ ≤ C * (γ i - τ) ^ 2 + C * a ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) hca
    _ = _ := (mul_add _ _ _).symm
  calc
    resolventWeight (γ i) τ a ≤ C / (1 + (γ i) ^ 2) := by
      unfold resolventWeight
      apply (div_le_div_iff₀ (show 0 < (γ i - τ) ^ 2 + a ^ 2 by positivity)
        (show 0 < 1 + (γ i) ^ 2 by positivity)).2
      simpa only [one_mul] using hden
    _ = C * (1 / (1 + (γ i) ^ 2)) := div_eq_mul_one_div _ _

noncomputable def diagonalFactor (x τ a : ℝ) : ℝ :=
  ((x - τ) ^ 2 + a ^ 2) / ((x - τ) ^ 2 + 1)

theorem diagonalFactor_pos (x τ : ℝ) {a : ℝ} (ha : 0 < a) :
    0 < diagonalFactor x τ a := by
  unfold diagonalFactor
  positivity

theorem diagonalFactor_eq (x τ a : ℝ) :
    diagonalFactor x τ a = 1 + (a ^ 2 - 1) * resolventWeight x τ 1 := by
  have h : (x - τ) ^ 2 + 1 ≠ 0 := by positivity
  simp only [diagonalFactor, resolventWeight, one_pow]
  field_simp [h] <;> ring

noncomputable def diagonalProduct {ι : Type*} (γ : ι → ℝ) (τ a : ℝ) : ℝ :=
  ∏' i, diagonalFactor (γ i) τ a

theorem diagonalLog_summable {ι : Type*} {γ : ι → ℝ}
    (hγ : Summable fun i => (1 : ℝ) / (1 + (γ i) ^ 2)) (τ a : ℝ) :
    Summable fun i => Real.log (diagonalFactor (γ i) τ a) := by
  simpa only [diagonalFactor_eq] using
    Real.summable_log_one_add_of_summable
      ((resolventWeight_summable hγ τ zero_lt_one).mul_left (a ^ 2 - 1))

theorem diagonalProduct_eq_exp {ι : Type*} {γ : ι → ℝ}
    (hγ : Summable fun i => (1 : ℝ) / (1 + (γ i) ^ 2)) (τ : ℝ)
    {a : ℝ} (ha : 0 < a) :
    diagonalProduct γ τ a = Real.exp (∑' i, Real.log (diagonalFactor (γ i) τ a)) :=
  (Real.rexp_tsum_eq_tprod (fun i => diagonalFactor_pos (γ i) τ ha)
    (diagonalLog_summable hγ τ a)).symm

theorem diagonalFactor_hasProd {ι : Type*} {γ : ι → ℝ}
    (hγ : Summable fun i => (1 : ℝ) / (1 + (γ i) ^ 2)) (τ : ℝ)
    {a : ℝ} (ha : 0 < a) :
    HasProd (fun i => diagonalFactor (γ i) τ a) (diagonalProduct γ τ a) := by
  rw [diagonalProduct_eq_exp hγ τ ha]
  exact Real.hasProd_of_hasSum_log (fun i => diagonalFactor_pos (γ i) τ ha)
    (diagonalLog_summable hγ τ a).hasSum

theorem diagonalProduct_pos {ι : Type*} {γ : ι → ℝ}
    (hγ : Summable fun i => (1 : ℝ) / (1 + (γ i) ^ 2)) (τ : ℝ)
    {a : ℝ} (ha : 0 < a) : 0 < diagonalProduct γ τ a := by
  rw [diagonalProduct_eq_exp hγ τ ha]
  exact Real.exp_pos _

theorem diagonalProduct_one {ι : Type*} (γ : ι → ℝ) (τ : ℝ) :
    diagonalProduct γ τ 1 = 1 := by
  simp [diagonalProduct, diagonalFactor_eq]

/-- The trace of the positive diagonal kernel, expressed as its convergent
sum of eigenvalues whenever the reference inverse-square sum converges. -/
noncomputable def resolventTrace {ι : Type*} (γ : ι → ℝ) (τ a : ℝ) : ℝ :=
  ∑' i, resolventWeight (γ i) τ a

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

/-- Complex Hilbert space of square summable families of zero occurrences. -/
noncomputable abbrev OccurrenceSpace (ι : Type*) := lp (fun _ : ι => ℂ) 2

/-- The coordinate resolvent of the real diagonal at the non-real parameter
`τ + a I`. -/
noncomputable def resolventEntry (x τ a : ℝ) : ℂ :=
  (⟨x - τ, -a⟩ : ℂ)⁻¹

theorem norm_resolventEntry_sq (x τ a : ℝ) :
    ‖resolventEntry x τ a‖ ^ 2 = resolventWeight x τ a := by
  rw [resolventEntry, norm_inv, inv_pow, Complex.sq_norm, Complex.normSq_apply]
  simp [resolventWeight, one_div, pow_two]

theorem norm_resolventEntry_le (x τ : ℝ) {a : ℝ} (ha : 0 < a) :
    ‖resolventEntry x τ a‖ ≤ 1 / a := by
  apply (sq_le_sq₀ (norm_nonneg (resolventEntry x τ a)) (show 0 ≤ 1 / a by positivity)).mp
  rw [norm_resolventEntry_sq, div_pow, one_pow]
  exact one_div_le_one_div_of_le (sq_pos_of_pos ha) (by nlinarith [sq_nonneg (x - τ)])

private noncomputable def diagonalLinear {ι : Type*} (c : ι → ℂ) (M : ℝ)
    (hc : ∀ i, ‖c i‖ ≤ M) : OccurrenceSpace ι →ₗ[ℂ] OccurrenceSpace ι where
  toFun v := ⟨fun i => c i * v i,
    ((lp.memℓp v).norm.const_mul M).mono fun i => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hc i) (norm_nonneg _)⟩
  map_add' v w := by
    apply lp.ext
    funext i
    exact mul_add _ _ _
  map_smul' z v := by
    apply lp.ext
    funext i
    change c i * (z * v i) = z * (c i * v i)
    ring

/-- The actual bounded resolvent multiplier on occurrence-indexed complex ℓ². -/
noncomputable def diagonalResolvent {ι : Type*} (γ : ι → ℝ) (τ : ℝ) {a : ℝ}
    (ha : 0 < a) : OccurrenceSpace ι →L[ℂ] OccurrenceSpace ι := by
  let c := fun i => resolventEntry (γ i) τ a
  let R := diagonalLinear c (1 / a) (fun i => norm_resolventEntry_le (γ i) τ ha)
  apply R.mkContinuous (1 / a)
  intro v
  calc
    ‖R v‖ ≤ ‖(1 / a : ℝ) • v‖ := by
      apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      intro i
      change ‖c i * v i‖ ≤ ‖(1 / a : ℝ) • v i‖
      rw [norm_mul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / a)]
      exact mul_le_mul_of_nonneg_right (norm_resolventEntry_le (γ i) τ ha) (norm_nonneg _)
    _ = (1 / a) * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / a)]

theorem diagonalResolvent_apply {ι : Type*} (γ : ι → ℝ) (τ : ℝ)
    {a : ℝ} (ha : 0 < a) (v : OccurrenceSpace ι) (i : ι) :
    diagonalResolvent γ τ ha v i = resolventEntry (γ i) τ a * v i := rfl

/-- Each column of the bounded operator is the corresponding scalar
resolvent times its unit coordinate vector. -/
theorem diagonalResolvent_single {ι : Type*} [DecidableEq ι] (γ : ι → ℝ) (τ : ℝ)
    {a : ℝ} (ha : 0 < a) (i : ι) :
    diagonalResolvent γ τ ha (lp.single 2 i 1) =
      lp.single 2 i (resolventEntry (γ i) τ a) := by
  apply lp.ext
  funext j
  by_cases hj : j = i
  · subst j
    rw [diagonalResolvent_apply, lp.single_apply_self, lp.single_apply_self, mul_one]
  · rw [diagonalResolvent_apply, lp.single_apply_ne _ _ _ hj,
      lp.single_apply_ne _ _ _ hj, mul_zero]

/-- The sum of squared column norms of the Hilbert resolvent equals the
resolvent trace. This exhibits Hilbert–Schmidt summability on its canonical
basis and gives the diagonal trace of its Gram operator. -/
theorem diagonalResolvent_columns_hasSum {ι : Type*} [DecidableEq ι] {γ : ι → ℝ}
    (hγ : Summable fun i => (1 : ℝ) / (1 + (γ i) ^ 2)) (τ : ℝ)
    {a : ℝ} (ha : 0 < a) :
    HasSum (fun i => ‖diagonalResolvent γ τ ha (lp.single 2 i 1)‖ ^ 2)
      (resolventTrace γ τ a) := by
  simpa only [resolventTrace, diagonalResolvent_single,
    lp.norm_single (show 0 < (2 : ℝ≥0∞) by norm_num), norm_resolventEntry_sq]
    using (resolventWeight_summable hγ τ ha).hasSum

/-- The positive Gram operator of the shifted Hilbert-space resolvent. -/
noncomputable def resolventGram {ι : Type*} (γ : ι → ℝ) (τ : ℝ) {a : ℝ}
    (ha : 0 < a) : OccurrenceSpace ι →L[ℂ] OccurrenceSpace ι :=
  (ContinuousLinearMap.adjoint (diagonalResolvent γ τ ha)).comp (diagonalResolvent γ τ ha)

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
