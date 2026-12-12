import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.Mass

/-!
# Separating finite prefixes by the exception parameter

The first K rows represent orders 3 through 2K + 1. Their complete
irrationality leaves only the tail, while one exception contributes
at least its denominator-two term.
-/

noncomputable section
namespace BKQ

open scoped Classical

def OddPrefix (K : ℕ) : Prop := ∀ j : ℕ, j < K → Irrational (oddValue j)

theorem prefix_iff_zeta (K : ℕ) :
    OddPrefix K ↔ ∀ k : ℕ, 1 ≤ k → k ≤ K →
      Irrational (riemannZeta ((2 * k + 1 : ℕ) : ℂ)).re := by
  constructor
  · intro h k hk hkK
    cases k with
    | zero => omega
    | succ j =>
      have hi := h j (by omega)
      rw [oddValue_eq_zeta] at hi
      exact hi
  · intro h j hj
    rw [oddValue_eq_zeta]
    exact h (j + 1) (Nat.succ_pos j) (by omega)

private theorem weight_shift_bound (j K : ℕ) :
    weight (j + K) ≤ weight j * (1 / 4 : ℝ) ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.add_succ, pow_succ, ← mul_assoc]
    linarith only [ih, weight_step (j + K)]

theorem prefix_parameter_le {K : ℕ} (h : OddPrefix K) :
    parameter ≤ (1 / 4 : ℝ) ^ K := by
  have hzero : (∑ j ∈ Finset.range K, exceptionWeight j) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [exceptionWeight, if_pos (h j (Finset.mem_range.mp hj))]
  have htail : Summable (fun j : ℕ => exceptionWeight (j + K)) :=
    (summable_nat_add_iff K).2 exception_summable
  have hle : ∀ j : ℕ, exceptionWeight (j + K) ≤ weight j * (1 / 4 : ℝ) ^ K :=
    fun j => (exception_le _).trans (weight_shift_bound j K)
  have hw := weight_total.mul_right ((1 / 4 : ℝ) ^ K)
  have hsum := htail.tsum_le_tsum hle hw.summable
  rw [hw.tsum_eq] at hsum
  unfold parameter rho
  rw [← exception_summable.sum_add_tsum_nat_add K, hzero, zero_add]
  linarith only [hsum]

theorem missing_parameter_ge {K : ℕ} (h : ¬ OddPrefix K) :
    2 * (1 / 4 : ℝ) ^ K ≤ parameter := by
  unfold OddPrefix at h
  obtain ⟨j, hj⟩ := not_forall.mp h
  have hjK : j < K := by
    by_contra hn
    exact hj fun hlt => (hn hlt).elim
  have hbad : ¬ Irrational (oddValue j) := fun hi => hj fun _ => hi
  have hp : (1 / 4 : ℝ) ^ K ≤ (1 / 4 : ℝ) ^ (j + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [pow_succ] at hp
  have hm := (weight_two_lower j).trans (one_exception hbad)
  unfold parameter
  linarith only [hp, hm]

end BKQ
end
