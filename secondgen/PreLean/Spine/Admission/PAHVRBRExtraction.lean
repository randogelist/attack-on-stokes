import PreLean.Spine.Admission.PAHVRBRShift

/-!
# Extracting a single coefficient from consecutive readings

At index m the associated integer is m + 1. The first m - 1 shifts
kill all earlier terms with potentially nonzero von Mangoldt weight.
Their factors depend only on the integer indices.
-/

noncomputable section

namespace Secondgen.Admission

open Filter
open scoped Topology

/-- The factor on an asymptotic geometric term is the same as on an exact one. -/
theorem brShift_scaled_limit (d m : ℕ) {u : ℕ → ℂ} {c : ℂ}
    (ht : Tendsto (fun N => u N / brBase m ^ N) atTop (𝓝 c)) :
    Tendsto (fun N => brShift d u N / brBase m ^ N) atTop (𝓝 (c * brFactor d m)) := by
  induction d with
  | zero => simpa only [brShift, brFactor, Finset.range_zero, Finset.prod_empty, mul_one] using ht
  | succ d ih =>
    have h := ((ih.comp (tendsto_add_atTop_nat 1)).mul_const (brBase m)).sub
      (ih.mul_const (brBase (d + 1)))
    rw [show c * brFactor (d + 1) m =
      c * brFactor d m * brBase m - c * brFactor d m * brBase (d + 1) by
        rw [brFactor_succ]; ring]
    refine h.congr' ?_
    filter_upwards with N
    change brShift d u (N + 1) / brBase m ^ (N + 1) * brBase m -
      brShift d u N / brBase m ^ N * brBase (d + 1) = _
    rw [pow_succ, div_mul_eq_div_div, div_mul_cancel₀ _ (brBase_ne m), brShift]
    ring

theorem brShift_prefix_zero (p : Poly) (d m N : ℕ)
    (hz : ∀ i, d < i → i < m → mangoldtBeta p.vars p i = 0) :
    brShift d (fun i => (8 / 27 : ℂ) * brPrefix p m i) N = 0 := by
  rw [brShift_prefix]
  apply Finset.sum_eq_zero
  intro i hi
  by_cases h0 : i = 0
  · subst i
    simp [mangoldtBeta, ArithmeticFunction.vonMangoldt_apply_one]
  rcases le_or_gt i d with h | h
  · rw [brFactor_zero (Nat.pos_of_ne_zero h0) h, mul_zero, zero_mul]
  · rw [hz i h (Finset.mem_range.mp hi), mul_zero, zero_mul, zero_mul]

/-- A gap of zero coefficients after the removed prefix is allowed. -/
theorem brShift_tail_limit (p : Poly) (u : ℕ → ℂ) (d m : ℕ)
    (hz : ∀ i, d < i → i < m → mangoldtBeta p.vars p i = 0)
    (ht : Tendsto (fun N => (u N - (8 / 27 : ℂ) * brPrefix p m N) / brBase m ^ N)
      atTop (𝓝 ((8 / 27 : ℂ) * mangoldtBeta p.vars p m))) :
    Tendsto (fun N => brShift d u N / brBase m ^ N) atTop
      (𝓝 ((8 / 27 : ℂ) * mangoldtBeta p.vars p m * brFactor d m)) := by
  refine (brShift_scaled_limit d m (u := fun i => u i - (8 / 27 : ℂ) * brPrefix p m i)
    ht).congr' ?_
  filter_upwards with N
  rw [brShift_sub, brShift_prefix_zero p d m N hz, sub_zero]

/-- The estimate uses the observed sequence u and the known bases alone. -/
def brEstimate (u : ℕ → ℂ) (m N : ℕ) : ℂ :=
  brShift (m - 1) u N / brBase m ^ N / ((8 / 27 : ℂ) * brFactor (m - 1) m)

theorem brEstimate_congr (m N : ℕ) {u v : ℕ → ℂ}
    (h : ∀ i, N ≤ i → i ≤ N + (m - 1) → u i = v i) :
    brEstimate u m N = brEstimate v m N := by
  rw [brEstimate, brEstimate, brShift_congr (m - 1) N h]

theorem brEstimate_rate_lt_one (m : ℕ) : ‖brBase (m + 1) / brBase m‖ < 1 := by
  have ha (n : ℕ) : 0 < 1 + point n := add_pos_of_pos_of_nonneg zero_lt_one (point_mem n).1
  rw [norm_div, brBase, brBase, Complex.norm_of_nonneg (ha _).le,
    Complex.norm_of_nonneg (ha _).le, div_lt_one (ha m)]
  exact add_lt_add_of_le_of_lt le_rfl (point_strictAnti (Nat.lt_succ_self m))

private theorem brEstimate_denom_ne (m : ℕ) :
    (8 / 27 : ℂ) * brFactor (m - 1) m ≠ 0 := by
  apply mul_ne_zero (by norm_num)
  cases m with
  | zero => simp [brFactor]
  | succ m => exact brFactor_ne (by omega)

theorem brEstimate_of_tail (p : Poly) (u : ℕ → ℂ) (m : ℕ)
    (ht : Tendsto (fun N => (u N - (8 / 27 : ℂ) * brPrefix p m N) / brBase m ^ N)
      atTop (𝓝 ((8 / 27 : ℂ) * mangoldtBeta p.vars p m))) :
    Tendsto (brEstimate u m) atTop (𝓝 (mangoldtBeta p.vars p m)) := by
  have h := (brShift_tail_limit p u (m - 1) m (by intros; omega) ht).div_const
    ((8 / 27 : ℂ) * brFactor (m - 1) m)
  rw [mul_comm (8 / 27 : ℂ) (mangoldtBeta p.vars p m), mul_assoc,
    mul_div_cancel_right₀ _ (brEstimate_denom_ne m)] at h
  exact h

variable (p : Poly) (k l : ℕ → ℕ) (hk : ∀ᶠ N in atTop, N ≤ k N) (hl : ∀ᶠ N in atTop, k N < l N)

include hk hl

theorem brEstimate_limit (m : ℕ) :
    Tendsto (brEstimate (brAdjusted p k l) m) atTop (𝓝 (mangoldtBeta p.vars p m)) :=
  brEstimate_of_tail p _ m (brAdjusted_tail_limit p k l hk hl m)

theorem brEstimate_relation_limit (hp : Relation p) (m : ℕ) :
    Tendsto (brEstimate (brDifference p k l) m) atTop (𝓝 (mangoldtBeta p.vars p m)) :=
  brEstimate_of_tail p _ m (brDifference_tail_limit p k l hk hl hp m)

/-- The first omitted integer controls the error, including when its weight vanishes. -/
theorem brEstimate_error_limit (m : ℕ) :
    Tendsto (fun N => (brEstimate (brAdjusted p k l) m N - mangoldtBeta p.vars p m) /
        (brBase (m + 1) / brBase m) ^ N) atTop
      (𝓝 (mangoldtBeta p.vars p (m + 1) * brFactor (m - 1) (m + 1) / brFactor (m - 1) m)) := by
  have he (N : ℕ) : brShift (m - 1) (fun i => (8 / 27 : ℂ) * brPrefix p (m + 1) i) N =
      (8 / 27 : ℂ) * mangoldtBeta p.vars p m * brFactor (m - 1) m * brBase m ^ N := by
    rw [brShift_prefix, Finset.sum_range_succ, ← brShift_prefix,
      brShift_prefix_zero p (m - 1) m N (by intros; omega), zero_add]
  have h := (brShift_scaled_limit (m - 1) (m + 1)
    (u := fun i => brAdjusted p k l i - (8 / 27 : ℂ) * brPrefix p (m + 1) i)
    (brAdjusted_tail_limit p k l hk hl (m + 1))).div_const ((8 / 27 : ℂ) * brFactor (m - 1) m)
  rw [mul_assoc (8 / 27 : ℂ), mul_div_mul_left _ _ (by norm_num : (8 / 27 : ℂ) ≠ 0)] at h
  refine h.congr' ?_
  filter_upwards with N
  rw [brShift_sub, he, brEstimate, div_pow]
  have h0 := brEstimate_denom_ne m
  have hf := right_ne_zero_of_mul h0
  have ha := brBase_ne m
  have hb := brBase_ne (m + 1)
  field_simp
  ring

end Secondgen.Admission
