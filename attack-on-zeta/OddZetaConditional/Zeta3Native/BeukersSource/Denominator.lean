import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

/-!
# Finite denominator arithmetic for the retained Beukers proof

Adapted from `Zeta3Irrational/d.lean`, by Junqi Liu and Jujian Zhang,
upstream commit `e8785315a01c8fbcddaa0fc03b3c8b29a61bc1f1`.

This module retains the finite least-common-multiple interface used by the
linear-form construction. It omits the original prime-counting and growth
arguments. Mathlib supplies the natural-number GCD instances. The square and
cube identities use its finite factorization API instead of duplicating the
original factor-product arguments.
-/

namespace Zeta3Beukers

def d (s : Finset ℕ) : ℕ := s.lcm id

theorem d_insert (s : Finset ℕ) (n : ℕ) : d (insert n s) = Nat.lcm n (d s) := by
  simp only [d, Finset.lcm_insert, id_eq]
  rfl

theorem d_empty : d (∅ : Finset ℕ) = 1 := by
  simp [d]

theorem dvd_d_of_mem (s : Finset ℕ) (n : ℕ) (h : n ∈ s) : n ∣ d s :=
  Finset.dvd_lcm h

theorem d_dvd_d_of_le (s t : Finset ℕ) (h : s ≤ t) : d s ∣ d t := by
  apply Finset.lcm_dvd
  intro n hn
  exact dvd_d_of_mem t n (h hn)

theorem d_ne_zero (s : Finset ℕ) (hs : 0 ∉ s) : d s ≠ 0 := by
  delta d
  intro h
  rw [Finset.lcm_eq_zero_iff] at h
  exact hs (by simpa using h)

theorem d_eq_zero (s : Finset ℕ) (hs : 0 ∈ s) : d s = 0 := by
  delta d
  exact Finset.lcm_eq_zero_iff.mpr ⟨0, hs, rfl⟩

private theorem lcm_pow_eq (a b k : ℕ) :
    (Nat.lcm a b) ^ k = Nat.lcm (a ^ k) (b ^ k) := by
  by_cases hk : k = 0
  · subst k
    simp
  by_cases ha : a = 0
  · simp [ha, hk]
  by_cases hb : b = 0
  · simp [hb, hk]
  apply Nat.eq_of_factorization_eq
    (pow_ne_zero _ (Nat.lcm_ne_zero ha hb))
    (Nat.lcm_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb))
  intro p
  simp only [Nat.factorization_pow, Nat.factorization_lcm ha hb,
    Nat.factorization_lcm (pow_ne_zero _ ha) (pow_ne_zero _ hb),
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.sup_apply]
  exact mul_max_of_nonneg _ _ (Nat.zero_le k)

theorem d_pow (s : Finset ℕ) (k : ℕ) :
    (d s) ^ k = d (s.image (· ^ k)) := by
  induction s using Finset.induction_on with
  | empty => simp [d]
  | @insert a s _ ih =>
    rw [d_insert, Finset.image_insert, d_insert, ← ih]
    exact lcm_pow_eq a (d s) k

theorem d_sq (s : Finset ℕ) : (d s) ^ 2 = d (s.image (· ^ 2)) :=
  d_pow s 2

theorem d_cube (s : Finset ℕ) : (d s) ^ 3 = d (s.image (· ^ 3)) :=
  d_pow s 3

theorem d_sq' (n : ℕ) :
    d (Finset.Icc 1 n) ^ 2 = d (Finset.Icc 1 n |>.image (· ^ 2)) :=
  d_sq _

theorem d_cube' (n : ℕ) :
    d (Finset.Icc 1 n) ^ 3 = d (Finset.Icc 1 n |>.image (· ^ 3)) :=
  d_cube _

/-- The retained denominator is definitionally Mathlib's native `Nat.lcmUpto`. -/
theorem denominator_eq_lcmUpto (n : ℕ) :
    d (Finset.Icc 1 n) = Nat.lcmUpto n := rfl

theorem fin_d_neq_zero (n : ℕ) : d (Finset.Icc 1 n) > 0 := by
  rw [denominator_eq_lcmUpto]
  exact Nat.lcmUpto_pos n

end Zeta3Beukers
