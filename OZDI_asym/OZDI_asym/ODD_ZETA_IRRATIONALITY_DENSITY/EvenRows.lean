import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Ring.Parity
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binomial rows for the odd-zeta anchors

The rows here sum over the zeta index at a fixed real argument x ≥ 1.
The two signs in the geometric series remove odd exponents. The parity
of the binomial order determines the sign of the second closed term.
-/

noncomputable section

namespace Secondgen.Admission.Anchored

/-- Restore the p initial zeros in the geometric series with binomial weights. -/
private theorem choose_row (p : ℕ) {r : ℝ} (hr : ‖r‖ < 1) :
    HasSum (fun n : ℕ => (n.choose p : ℝ) * r ^ n) (r ^ p / (1 - r) ^ (p + 1)) := by
  have hz : (∑ i ∈ Finset.range p, (i.choose p : ℝ) * r ^ i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi)]
  rw [← hasSum_nat_add_iff' p, hz, sub_zero, ← mul_one_div]
  apply ((hasSum_choose_mul_geometric_of_norm_lt_one p hr).mul_left (r ^ p)).congr_fun
  intro n
  rw [pow_add]
  ring

private def signedTerm (p : ℕ) (u v : ℝ) (n : ℕ) : ℝ :=
  (n.choose p : ℝ) * (u / v) ^ n / v

private theorem signed_row (p : ℕ) (u v : ℝ) (hv : v ≠ 0) (h : ‖u / v‖ < 1) :
    HasSum (signedTerm p u v) (u ^ p / (v - u) ^ (p + 1)) := by
  have hs := (choose_row p h).div_const v
  have he : (u / v) ^ p / (1 - u / v) ^ (p + 1) / v = u ^ p / (v - u) ^ (p + 1) := by
    rw [one_sub_div hv, div_right_comm, div_pow,
      show u ^ p / v ^ p / v = u ^ p / (v ^ p * v) from div_div _ _ _, ← pow_succ v p,
      div_pow, div_div_div_cancel_right₀ (pow_ne_zero _ hv)]
  rw [he] at hs
  exact hs

private theorem double_term (x c : ℝ) (n : ℕ) :
    c * (1 / 2 : ℝ) ^ n * (1 / x ^ (n + 1)) =
      c * (1 / (2 * x)) ^ n / (2 * x) + c * (1 / (2 * x)) ^ n / (2 * x) := by
  simp only [pow_succ x n, div_eq_mul_inv, mul_inv_rev, mul_pow, inv_pow]
  ring

/-- Adding the two signed rows keeps n = 2j + 2. Positivity of p removes n = 0. -/
private theorem parity_row (p : ℕ) (hp : 0 < p) (x : ℝ) (hx : 1 ≤ x) :
    HasSum (fun j : ℕ =>
      ((2 * j + 2).choose p : ℝ) * (1 / 2 : ℝ) ^ (2 * j + 2) * (1 / x ^ (2 * j + 3)))
      (1 / (2 * x - 1) ^ (p + 1) + (-1 : ℝ) ^ p / (2 * x + 1) ^ (p + 1)) := by
  have hv : 0 < 2 * x := by linarith
  have hr : ‖(1 : ℝ) / (2 * x)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_one hv), div_lt_iff₀ hv]
    linarith
  have hn : ‖(-1 : ℝ) / (2 * x)‖ < 1 := by rw [neg_div, norm_neg]; exact hr
  let F (n : ℕ) := signedTerm p 1 (2 * x) n + signedTerm p (-1) (2 * x) n
  have hs : HasSum F
      (1 / (2 * x - 1) ^ (p + 1) + (-1 : ℝ) ^ p / (2 * x + 1) ^ (p + 1)) := by
    simpa only [F, one_pow, sub_neg_eq_add] using
      (signed_row p 1 (2 * x) hv.ne' hr).add (signed_row p (-1) (2 * x) hv.ne' hn)
  have hi : Function.Injective (fun j : ℕ => 2 * j + 2) := by
    intro a b hab
    change 2 * a + 2 = 2 * b + 2 at hab
    omega
  have hz : ∀ n : ℕ, n ∉ Set.range (fun j : ℕ => 2 * j + 2) → F n = 0 := by
    intro n hmiss
    by_cases h0 : n = 0
    · subst n
      simp [F, signedTerm, Nat.choose_eq_zero_of_lt hp]
    have hmod : n % 2 ≠ 0 := by
      intro he
      exact hmiss ⟨n / 2 - 1, by dsimp; omega⟩
    have ho : Odd n := ⟨n / 2, by omega⟩
    simp only [F, signedTerm, neg_div, ho.neg_pow]
    ring
  have heven := (hi.hasSum_iff hz).mpr hs
  apply heven.congr_fun
  intro j
  have hj : Even (2 * j + 2) := ⟨j + 1, by omega⟩
  simp only [Function.comp_apply, F, signedTerm, neg_div, hj.neg_pow]
  exact double_term x ((2 * j + 2).choose p : ℝ) (2 * j + 2)

/-- A positive row at even binomial order. -/
theorem even_row (k : ℕ) (x : ℝ) (hx : 1 ≤ x) :
    HasSum (fun j : ℕ =>
      ((2 * j + 2).choose (2 * k + 2) : ℝ) * (1 / 2 : ℝ) ^ (2 * j + 2) *
        (1 / x ^ (2 * j + 3)))
      (1 / (2 * x - 1) ^ (2 * k + 3) + 1 / (2 * x + 1) ^ (2 * k + 3)) := by
  have he : Even (2 * k + 2) := ⟨k + 1, by omega⟩
  simpa only [he.neg_one_pow] using parity_row (2 * k + 2) (by omega) x hx

/-- A telescoping row at odd binomial order. -/
theorem odd_row (k : ℕ) (x : ℝ) (hx : 1 ≤ x) :
    HasSum (fun j : ℕ =>
      ((2 * j + 2).choose (2 * k + 1) : ℝ) * (1 / 2 : ℝ) ^ (2 * j + 2) *
        (1 / x ^ (2 * j + 3)))
      (1 / (2 * x - 1) ^ (2 * k + 2) - 1 / (2 * x + 1) ^ (2 * k + 2)) := by
  have ho : Odd (2 * k + 1) := ⟨k, rfl⟩
  simpa only [ho.neg_pow, one_pow, neg_div, sub_eq_add_neg] using
    parity_row (2 * k + 1) (by omega) x hx

#print axioms even_row
#print axioms odd_row

end Secondgen.Admission.Anchored

end
