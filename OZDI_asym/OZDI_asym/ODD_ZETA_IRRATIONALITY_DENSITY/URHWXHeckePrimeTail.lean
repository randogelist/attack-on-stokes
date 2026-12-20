import Mathlib.Algebra.IsPrimePow
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# WX-01. Absolute convergence of an Euler logarithm difference

At almost all primes require equality only at exponents below d.
The remaining prime powers admit a product majorant when d * re s > 1.
No convergence or equality of the separate series in that region is used.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX01

open Filter

/-- Only the difference is constrained. The exceptional primes can include
ramified places. Their low powers form a finite set of indices. -/
structure PrimeMatch (a b : ℕ → ℂ) (d : ℕ) : Prop where
  support : ∀ n : ℕ, a n ≠ b n → IsPrimePow n
  low : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ m : ℕ, 0 < m → m < d → a (p ^ m) = b (p ^ m)
  high : ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℕ, p.Prime → ∀ m : ℕ, d ≤ m →
    ‖a (p ^ m) - b (p ^ m)‖ ≤ C

namespace PrimeMatch

variable {a b : ℕ → ℂ} {d : ℕ}

private theorem tail (h : PrimeMatch a b d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, a n ≠ b n →
      ‖a n - b n‖ ≤ C ∧ ∃ p j : ℕ, 2 ≤ p ∧ p ^ (d + j) = n := by
  obtain ⟨C, hC, hi⟩ := h.high
  obtain ⟨N, hN⟩ := eventually_atTop.1 h.low
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_gt_atTop (N ^ d)] with n hn
  intro hne
  obtain ⟨p, m, hp, hm, rfl⟩ := (isPrimePow_nat_iff n).mp (h.support n hne)
  have hd : d ≤ m := by
    refine le_of_not_gt fun hlt => ?_
    by_cases hnp : N ≤ p
    · exact hne (hN p hnp hp m hm hlt)
    · exact (not_le_of_gt hn) ((Nat.pow_le_pow_right hp.pos hlt.le).trans
        (Nat.pow_le_pow_left (le_of_not_ge hnp) d))
  exact ⟨hi p hp m hd, p, m - d, hp.two_le, by rw [Nat.add_sub_of_le hd]⟩

/-- Give every integer a distinct pair. Row zero stores indices outside
the high powers, so the comparison requires no prime enumeration. -/
private theorem coding (d : ℕ) :
    ∃ f : ℕ → ℕ × ℕ, Function.Injective f ∧ ∀ n : ℕ,
      (∃ p j : ℕ, 2 ≤ p ∧ p ^ (d + j) = n) →
        2 ≤ (f n).1 ∧ (f n).1 ^ (d + (f n).2) = n := by
  let decode := fun u : ℕ × ℕ => if u.1 = 0 then u.2 else u.1 ^ (d + u.2)
  have hex (n : ℕ) : ∃ u : ℕ × ℕ, decode u = n ∧
      ((∃ p j : ℕ, 2 ≤ p ∧ p ^ (d + j) = n) →
        2 ≤ u.1 ∧ u.1 ^ (d + u.2) = n) := by
    by_cases h : ∃ p j : ℕ, 2 ≤ p ∧ p ^ (d + j) = n
    · obtain ⟨p, j, hp, he⟩ := h
      exact ⟨(p, j), by simp [decode, show p ≠ 0 by omega, he], fun _ => ⟨hp, he⟩⟩
    · exact ⟨(0, n), by simp [decode], fun hh => (h hh).elim⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice hex
  have inv : Function.LeftInverse decode f := fun n => (hf n).1
  exact ⟨f, inv.injective, fun n => (hf n).2⟩

private theorem power_bound {x : ℝ} (hx : 0 < x) {p : ℕ} (hp : 2 ≤ p) (d j : ℕ) :
    (((p ^ (d + j) : ℕ) : ℝ) ^ (-x)) ≤
      (p : ℝ) ^ ((d : ℝ) * -x) * ((2 : ℝ) ^ (-x)) ^ j := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 < (p : ℝ) := lt_of_lt_of_le (by norm_num) hp'
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul hp0.le, Nat.cast_add, add_mul,
    Real.rpow_add hp0, mul_comm (j : ℝ) (-x), Real.rpow_mul_natCast hp0.le]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity)
      (Real.rpow_le_rpow_of_nonpos (by norm_num) hp' (neg_nonpos.mpr hx.le)) j)
    (by positivity)

/-- A product of a p-series over all bases and a geometric series over
excess exponents bounds the Euler difference after a finite prefix. -/
theorem summable (h : PrimeMatch a b d) {s : ℂ} (hs : 0 < s.re)
    (hd : 1 < (d : ℝ) * s.re) : LSeriesSummable (a - b) s := by
  obtain ⟨C, hC, ht⟩ := h.tail
  obtain ⟨f, hf, he⟩ := coding d
  let r := (2 : ℝ) ^ (-s.re)
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hs)
  have hp : Summable (fun p : ℕ => (p : ℝ) ^ ((d : ℝ) * -s.re)) :=
    Real.summable_nat_rpow.mpr (by rw [mul_neg]; exact neg_lt_neg hd)
  have hj : Summable (fun j : ℕ => r ^ j) := summable_geometric_of_lt_one hr hr'
  have hg := hp.mul_of_nonneg hj (fun p => Real.rpow_nonneg (Nat.cast_nonneg p) _)
    (fun j => pow_nonneg hr j)
  refine Summable.of_norm_bounded_eventually_nat ((hg.comp_injective hf).mul_left C) ?_
  filter_upwards [ht, eventually_gt_atTop 0] with n hn hn0
  change ‖LSeries.term (a - b) s n‖ ≤
    C * (((f n).1 : ℝ) ^ ((d : ℝ) * -s.re) * r ^ (f n).2)
  rw [LSeries.norm_term_eq, if_neg hn0.ne', Pi.sub_apply, div_eq_mul_inv,
    ← Real.rpow_neg (Nat.cast_nonneg n)]
  by_cases hab : a n = b n
  · rw [hab, sub_self, norm_zero, zero_mul]
    positivity
  obtain ⟨hb, hpow⟩ := hn hab
  obtain ⟨hp', heq⟩ := he n hpow
  refine mul_le_mul hb ?_ (by positivity) hC
  have hi := power_bound hs hp' d (f n).2
  rw [heq] at hi
  exact hi

theorem abscissa (h : PrimeMatch a b d) (hd : 0 < d) :
    LSeries.abscissaOfAbsConv (a - b) ≤ ((1 / (d : ℝ) : ℝ) : EReal) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable ?_
  intro x hx
  apply h.summable
  · exact lt_trans (one_div_pos.mpr hd') hx
  · rw [Complex.ofReal_re, mul_comm]
    exact (div_lt_iff₀ hd').mp hx

theorem analytic (h : PrimeMatch a b d) (hd : 0 < d) {s : ℂ}
    (hs : 1 / (d : ℝ) < s.re) : AnalyticAt ℂ (LSeries (a - b)) s :=
  LSeries_analyticOnNhd _ s ((h.abscissa hd).trans_lt (EReal.coe_lt_coe_iff.mpr hs))

/-- The arithmetic input at d = 3 only compares p and p² outside S.
The norm bound is on the difference at powers of exponent at least 3. -/
theorem of_primes_squares (S : Finset ℕ)
    (support : ∀ n : ℕ, a n ≠ b n → IsPrimePow n)
    (good : ∀ p : ℕ, p.Prime → p ∉ S → a p = b p ∧ a (p ^ 2) = b (p ^ 2))
    (bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℕ, p.Prime → ∀ m : ℕ, 3 ≤ m →
      ‖a (p ^ m) - b (p ^ m)‖ ≤ C) : PrimeMatch a b 3 := by
  refine ⟨support, ?_, bound⟩
  filter_upwards [eventually_gt_atTop (S.sup id)] with p hp
  intro hprime m hm hlt
  have hout : p ∉ S := fun hin => (not_le_of_gt hp) (Finset.le_sup (f := id) hin)
  rcases show m = 1 ∨ m = 2 by omega with rfl | rfl
  · simpa only [pow_one] using (good p hprime hout).1
  · exact (good p hprime hout).2

end PrimeMatch

#print axioms PrimeMatch.summable
#print axioms PrimeMatch.abscissa
#print axioms PrimeMatch.analytic
#print axioms PrimeMatch.of_primes_squares

end Secondgen.Admission.OddURH.WX01

end
