import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! The diagonal product and bounded resolvent on the Hilbert space of zero occurrences. -/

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

theorem diagonalProduct_pos {ι : Type*} {γ : ι → ℝ}
    (hγ : Summable fun i => (1 : ℝ) / (1 + (γ i) ^ 2)) (τ : ℝ)
    {a : ℝ} (ha : 0 < a) : 0 < diagonalProduct γ τ a := by
  rw [diagonalProduct_eq_exp hγ τ ha]
  exact Real.exp_pos _

/-- The trace of the positive diagonal kernel, expressed as its convergent
sum of eigenvalues whenever the reference inverse-square sum converges. -/
noncomputable def resolventTrace {ι : Type*} (γ : ι → ℝ) (τ a : ℝ) : ℝ :=
  ∑' i, resolventWeight (γ i) τ a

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

end AHVR
