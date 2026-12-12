import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.Weights

/-! The exception mass occurs in the evaluation, never in the definition
of the prime averages. All comparisons use nonnegative, summable families. -/

noncomputable section
namespace BKQ

open scoped Classical

def exceptionWeight (k : ℕ) : ℝ :=
  if Irrational (oddValue k) then 0 else weight k

def rho : ℝ := ∑' k : ℕ, exceptionWeight k

def parameter : ℝ := 4 * rho

/-- Apéry's theorem is isolated as an explicit input to the upper bound. -/
def AperyAtThree : Prop := Irrational (riemannZeta 3).re

theorem allOdd_iff_rows :
    AllOddIrrational ↔ ∀ k : ℕ, Irrational (oddValue k) := by
  constructor
  · intro h k
    rw [oddValue_eq_zeta]
    exact h (k + 1) (Nat.succ_pos k)
  · intro h k hk
    cases k with
    | zero => omega
    | succ k =>
      have hi := h k
      rw [oddValue_eq_zeta] at hi
      exact hi

theorem exception_nonneg (k : ℕ) : 0 ≤ exceptionWeight k := by
  unfold exceptionWeight
  split
  · exact le_rfl
  · exact (weight_pos k).le

theorem exception_le (k : ℕ) : exceptionWeight k ≤ weight k := by
  unfold exceptionWeight
  split
  · exact (weight_pos k).le
  · exact le_rfl

theorem exception_summable : Summable exceptionWeight :=
  weight_total.summable.of_nonneg_of_le exception_nonneg exception_le

theorem rho_nonneg : 0 ≤ rho := tsum_nonneg exception_nonneg

theorem parameter_nonneg : 0 ≤ parameter :=
  mul_nonneg (by norm_num) rho_nonneg

theorem one_exception {k : ℕ} (h : ¬ Irrational (oddValue k)) :
    weight k ≤ rho := by
  have he := exception_summable.le_tsum k (fun j _ => exception_nonneg j)
  change exceptionWeight k ≤ rho at he
  rw [exceptionWeight, if_neg h] at he
  exact he

theorem rho_zero_iff : rho = 0 ↔ AllOddIrrational := by
  rw [allOdd_iff_rows]
  constructor
  · intro hz k
    by_contra h
    exact (ne_of_gt ((weight_pos k).trans_le (one_exception h))) hz
  · intro h
    have e : exceptionWeight = fun _ => 0 := by
      funext k
      simp only [exceptionWeight, if_pos (h k)]
    rw [rho, e, tsum_zero]

theorem parameter_zero_iff : parameter = 0 ↔ AllOddIrrational := by
  unfold parameter
  rw [mul_eq_zero, or_iff_right (by norm_num : (4 : ℝ) ≠ 0), rho_zero_iff]

/-- The non-strict upper bound is sufficient for the closed parameter interval. -/
theorem rho_upper (ha : AperyAtThree) : rho ≤ 1 / 16 := by
  have h0 : Irrational (oddValue 0) := by
    rw [oddValue_eq_zeta]
    simpa [AperyAtThree, oddOrder] using ha
  have e0 : exceptionWeight 0 = 0 := if_pos h0
  have ht : Summable (fun k : ℕ => exceptionWeight (k + 1)) :=
    (summable_nat_add_iff 1).2 exception_summable
  have hle : ∀ k : ℕ, exceptionWeight (k + 1) ≤ weight k * (1 / 4) := by
    intro k
    calc
      _ ≤ weight (k + 1) := exception_le _
      _ ≤ weight k / 4 := weight_step k
      _ = weight k * (1 / 4) := by ring
  have hw := weight_total.mul_right (1 / 4 : ℝ)
  unfold rho
  rw [exception_summable.tsum_eq_zero_add, e0, zero_add]
  exact (ht.tsum_le_tsum hle hw.summable).trans (by rw [hw.tsum_eq]; norm_num)

theorem parameter_upper (ha : AperyAtThree) : parameter ≤ 1 / 4 := by
  unfold parameter
  linarith [rho_upper ha]

end BKQ
end
