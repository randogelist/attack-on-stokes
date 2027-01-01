/- Adapted from Level.Descent.Density.Octave by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Ends
public import FrozenDescent.Density.Harm

/-! Exact exponential moments on a binary octave. -/

@[expose] public section
namespace CollatzLocal.Descent
open Finset CollatzLocal.Rival CollatzLocal.Slide

def octave (n : ℕ) : Finset ℕ := Ico (2 ^ n) (2 ^ (n + 1))

theorem moment_range (a : ℝ) {n t : ℕ} (ht : t ≤ n) :
    ∑ x ∈ range (2 ^ n), a ^ oddCount x t = 2 ^ (n - t) * (1 + a) ^ t := by
  induction n, ht using Nat.le_induction with
  | base => simp [bit_moment]
  | succ n hn ih =>
    rw [pow_succ, mul_two, sum_range_add]
    have h : ∑ x ∈ range (2 ^ n), a ^ oddCount (2 ^ n + x) t =
        ∑ x ∈ range (2 ^ n), a ^ oddCount x t := by
      apply sum_congr rfl
      intro i _
      rw [Nat.add_comm, count_period _ _ _ hn]
    rw [h, ih, show n + 1 - t = n - t + 1 by omega, pow_succ (2 : ℝ)]
    ring

theorem oct_moment (a : ℝ) {n t : ℕ} (ht : t ≤ n) :
    ∑ x ∈ octave n, a ^ oddCount x t = 2 ^ n * ((1 + a) / 2) ^ t := by
  rw [octave, sum_Ico_eq_sub _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ n)),
    moment_range a (Nat.le_succ_of_le ht), moment_range a ht,
    show n + 1 - t = n - t + 1 by omega, pow_succ, div_pow,
    ← mul_div_assoc, eq_div_iff (by positivity)]
  conv => rhs; rw [show n = n - t + t by omega, pow_add]
  ring

theorem cover_moment (A : Finset ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n t : ℕ}
    (ht : t ≤ n) (sub : A ⊆ octave n)
    (test : ∀ x ∈ A, b ≤ a ^ oddCount x t) :
    harm A ≤ ((1 + a) / 2) ^ t / b := by
  rw [le_div_iff₀ hb, harm, sum_mul]
  calc
    _ ≤ ∑ x ∈ A, a ^ oddCount x t / (2 : ℝ) ^ n := by
      refine sum_le_sum fun x hx => ?_
      have hx' : (2 : ℝ) ^ n ≤ x := by exact_mod_cast (mem_Ico.mp (sub hx)).1
      rw [one_div, inv_mul_eq_div]
      exact (div_le_div_of_nonneg_left hb.le (by positivity) hx').trans
        (div_le_div_of_nonneg_right (test x hx) (by positivity))
    _ ≤ ∑ x ∈ octave n, a ^ oddCount x t / (2 : ℝ) ^ n :=
      sum_le_sum_of_subset_of_nonneg sub (by intro x _ _; positivity)
    _ = _ := by rw [← sum_div, oct_moment a ht, mul_div_cancel_left₀ _ (by positivity)]

end CollatzLocal.Descent
end
