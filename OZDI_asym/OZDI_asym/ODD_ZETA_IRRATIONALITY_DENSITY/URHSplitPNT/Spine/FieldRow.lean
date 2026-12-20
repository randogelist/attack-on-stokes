import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHSplitPNT.Spine.PrimeSums

/-!
# Completely split primes inside the Dedekind Euler row

Each split prime contributes the full degree to the first logarithmic
coefficient. The other coefficients are nonnegative. Subtract the pole
row only after making this comparison. The first Riesz mean then uses
the same prefix convention as WX06.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.SplitPNT

open WX03.Descent Infrastructure SelectedRealization WX06
open scoped Classical

variable (K : Type) [Field K] [NumberField K]

/-- Every prime above n has ramification index and inertia degree one. -/
def splits (n : ℕ) : Prop :=
  ∃ hn : n.Prime, Split K ⟨n, hn⟩

def fieldWeight : ℕ → ℝ :=
  weight (Module.finrank ℚ K) (splits K)

private theorem log_nat_nonneg (n : ℕ) : 0 ≤ Real.log (n : ℝ) := by
  by_cases hn : n = 0
  · simp [hn]
  · have h : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    exact Real.log_nonneg (by exact_mod_cast h)

theorem fieldWeight_upper :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, fieldWeight K n ≤ D * Real.log (n : ℝ) := by
  refine ⟨(Module.finrank ℚ K : ℝ), by positivity, ?_⟩
  intro n
  unfold fieldWeight weight
  split
  · exact le_rfl
  · exact mul_nonneg (Nat.cast_nonneg _) (log_nat_nonneg n)

/-- Each place power contributes the reciprocal of its positive exponent. -/
theorem fieldRow_re_nonneg (n : ℕ) : 0 ≤ (fieldRow K n).re := by
  rw [fieldRow, WX01.PlaceLog.coeff, Complex.re_sum]
  refine Finset.sum_nonneg fun x _ => ?_
  have he : WX01.PlaceLog.weight (fun _ : WX02.Place K => (1 : ℂ)) x =
      ((1 / ((x.2 : ℝ) + 1) : ℝ) : ℂ) := by
    simp only [WX01.PlaceLog.weight, one_pow, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_add, Complex.ofReal_natCast]
  rw [he, Complex.ofReal_re]
  positivity

theorem fieldWeight_le_logMul (n : ℕ) :
    fieldWeight K n ≤ (LSeries.logMul (fieldRow K) n).re := by
  have hp : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hl : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    rw [Complex.ofReal_log hp, Complex.ofReal_natCast]
  rw [LSeries.logMul, hl, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, fieldWeight, weight]
  by_cases h : n.Prime ∧ splits K n
  · rw [if_pos h]
    obtain ⟨hn, hs⟩ := h.2
    have he : fieldRow K n = (Module.finrank ℚ K : ℂ) :=
      (row_split K ⟨n, hn⟩).mpr hs
    rw [he, ← Complex.ofReal_natCast, Complex.ofReal_re]
    exact le_of_eq (mul_comm _ _)
  · rw [if_neg h]
    exact mul_nonneg (log_nat_nonneg n) (fieldRow_re_nonneg K n)

private theorem onePole_le_one (n : ℕ) : (onePole.row (n + 1)).re ≤ 1 := by
  by_cases hn : n = 0
  · subst n
    have h : onePole.row 1 = 0 := by
      simpa [PoleList.mainTerm] using onePole.main_one
    simp [h]
  · simp [onePole_row (n + 1) (by omega)]

private theorem theta_sum_bound (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), fieldWeight K n) - (N : ℝ) ≤
      (fieldError K N).re := by
  induction N with
  | zero => simp [fieldWeight, weight, fieldError, partial_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    change (∑ n ∈ Finset.range (N + 1), fieldWeight K n) + fieldWeight K (N+1) -
      ((N : ℝ) + 1) ≤ (fieldError K (N+1)).re
    have hstep : fieldError K (N + 1) - fieldError K N =
        LSeries.logMul (fieldRow K) (N + 1) - onePole.row (N + 1) := by
      unfold fieldError
      rw [partial_step, Pi.sub_apply]
    have hs := congrArg Complex.re hstep
    simp only [Complex.sub_re] at hs
    linarith only [ih, hs, fieldWeight_le_logMul K (N + 1), onePole_le_one N]

theorem theta_bound (N : ℕ) :
    theta (Module.finrank ℚ K) (splits K) (N : ℝ) - (N : ℝ) ≤
      (fieldError K N).re := by
  rw [theta, Nat.floor_natCast]
  exact theta_sum_bound K N

private theorem mean_index_le (N : ℕ) :
    (∑ k ∈ Finset.range N, (k : ℝ)) / (N : ℝ) ≤ (N : ℝ) / 2 := by
  have h : (∑ k ∈ Finset.range N, (k : ℝ)) ≤ (N : ℝ) / 2 * (N : ℝ) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      nlinarith only [ih]
  by_cases hN : N = 0
  · simp [hN]
  · exact (div_le_iff₀ (by positivity : 0 < (N : ℝ))).mpr h

theorem riesz_bound (N : ℕ) :
    riesz (fieldWeight K) N - (N : ℝ) / 2 ≤ prefixAverage (fieldError K) N := by
  have hs : (∑ k ∈ Finset.range N,
      ((∑ n ∈ Finset.range (k + 1), fieldWeight K n) - (k : ℝ))) ≤
      prefixReal (fieldError K) N := by
    unfold prefixReal
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : k = 0
    · subst k
      simpa [fieldError, partial_zero] using theta_sum_bound K 0
    · rw [if_neg hk]
      exact theta_sum_bound K k
  rw [Finset.sum_sub_distrib] at hs
  have hd := div_le_div_of_nonneg_right hs (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  rw [sub_div, prefix_eq_riesz] at hd
  exact (sub_le_sub_left (mean_index_le N) (riesz (fieldWeight K) N)).trans hd

end Secondgen.Admission.OddURH.SplitPNT

end
