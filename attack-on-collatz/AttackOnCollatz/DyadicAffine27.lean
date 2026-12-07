import AttackOnCollatz.PrefixIdentities
import AttackOnCollatz.Constructive27

/-!
# Dyadic affine generators for the `20 mod 27` return system

The existing prefix theorem says that a depth-`k` dyadic cylinder is affine in
its quotient variable. This module packages that statement in the scaled form
used by `AffineReturnCertificate27`.

No finite coverage theorem is asserted here. The result removes the affine
identity from the list of future proof obligations: once a first-return depth
and dyadic residue are selected, the numerator, denominator and shift are
computed canonically.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-- The multiplicative numerator on a depth-`k` dyadic cylinder. -/
def prefixNumerator (k r : ℕ) : ℕ :=
  3 ^ oddCount k r

/-- The denominator on a depth-`k` shortcut cylinder. -/
def prefixDenominator (k : ℕ) : ℕ :=
  2 ^ k

/-- The nonnegative affine translation attached to a dyadic prefix. -/
def prefixShift (k r : ℕ) : ℕ :=
  prefixDenominator k * iterate k r - prefixNumerator k r * r

/-- The weighted lower estimate retaining the exact odd-step numerator. -/
theorem weighted_iterate_lower (k n : ℕ) :
    prefixNumerator k n * n ≤ prefixDenominator k * iterate k n := by
  induction k generalizing n with
  | zero =>
      simp [prefixNumerator, prefixDenominator, oddCount, iterate]
  | succ k ih =>
      by_cases he : n % 2 = 0
      · have hn : ¬ n % 2 = 1 := by omega
        have hrec :
            3 ^ oddCount k (step n) * step n ≤
              2 ^ k * iterate k (step n) := by
          simpa [prefixNumerator, prefixDenominator] using ih (step n)
        have htwostep : 2 * step n = n := two_mul_step_even n he
        simp only [prefixNumerator, prefixDenominator, oddCount, if_neg hn,
          Nat.zero_add, iterate, pow_succ]
        calc
          3 ^ oddCount k (step n) * n =
              3 ^ oddCount k (step n) * (2 * step n) := by
            rw [htwostep]
          _ = 2 * (3 ^ oddCount k (step n) * step n) := by ring
          _ ≤ 2 * (2 ^ k * iterate k (step n)) :=
            Nat.mul_le_mul_left 2 hrec
          _ = 2 ^ k * 2 * iterate k (step n) := by ring
      · have ho : n % 2 = 1 := by omega
        have hrec :
            3 ^ oddCount k (step n) * step n ≤
              2 ^ k * iterate k (step n) := by
          simpa [prefixNumerator, prefixDenominator] using ih (step n)
        have htwostep : 2 * step n = 3 * n + 1 :=
          two_mul_step_odd n ho
        have hstep : 3 * n ≤ 2 * step n := by omega
        simp only [prefixNumerator, prefixDenominator, oddCount, if_pos ho,
          iterate]
        rw [show 1 + oddCount k (step n) = oddCount k (step n) + 1 by omega]
        simp only [pow_succ]
        calc
          (3 ^ oddCount k (step n) * 3) * n =
              3 ^ oddCount k (step n) * (3 * n) := by ring
          _ ≤ 3 ^ oddCount k (step n) * (2 * step n) :=
            Nat.mul_le_mul_left _ hstep
          _ = 2 * (3 ^ oddCount k (step n) * step n) := by ring
          _ ≤ 2 * (2 ^ k * iterate k (step n)) :=
            Nat.mul_le_mul_left 2 hrec
          _ = 2 ^ k * 2 * iterate k (step n) := by ring

/-- The shift definition exactly completes the scaled affine identity at the
residue representative. -/
theorem prefixShift_spec (k r : ℕ) :
    prefixNumerator k r * r + prefixShift k r =
      prefixDenominator k * iterate k r := by
  unfold prefixShift
  exact Nat.add_sub_of_le (weighted_iterate_lower k r)

/-- Scaled affine formula on an explicitly written dyadic cylinder. -/
theorem shortcut_affine_prefix_scaled (k u r : ℕ) :
    prefixDenominator k * iterate k (prefixDenominator k * u + r) =
      prefixNumerator k r * (prefixDenominator k * u + r) +
        prefixShift k r := by
  change 2 ^ k * iterate k (2 ^ k * u + r) =
    3 ^ oddCount k r * (2 ^ k * u + r) + prefixShift k r
  rw [shortcut_affine_prefix]
  have hshift := prefixShift_spec k r
  change 3 ^ oddCount k r * r + prefixShift k r =
    2 ^ k * iterate k r at hshift
  calc
    2 ^ k * (3 ^ oddCount k r * u + iterate k r) =
        3 ^ oddCount k r * (2 ^ k * u) +
          2 ^ k * iterate k r := by ring
    _ = 3 ^ oddCount k r * (2 ^ k * u) +
          (3 ^ oddCount k r * r + prefixShift k r) := by
      rw [hshift]
    _ = 3 ^ oddCount k r * (2 ^ k * u + r) +
          prefixShift k r := by ring

/-- Canonical scaled affine formula for every input, using its dyadic residue. -/
theorem shortcut_affine_mod_scaled (k n : ℕ) :
    prefixDenominator k * iterate k n =
      prefixNumerator k (n % prefixDenominator k) * n +
        prefixShift k (n % prefixDenominator k) := by
  have hdecomp :
      prefixDenominator k * (n / prefixDenominator k) +
          n % prefixDenominator k = n := by
    rw [Nat.add_comm]
    exact Nat.mod_add_div n (prefixDenominator k)
  have h := shortcut_affine_prefix_scaled
    k (n / prefixDenominator k) (n % prefixDenominator k)
  rwa [hdecomp] at h

/-- The same identity expressed through the separately checked
`FrontierSuper` dynamics. -/
theorem frontier_affine_mod_scaled (k n : ℕ) :
    prefixDenominator k *
        FrontierSuper.iter FrontierSuper.shortcut k n =
      prefixNumerator k (n % prefixDenominator k) * n +
        prefixShift k (n % prefixDenominator k) := by
  rw [← iterate_eq_frontier]
  exact shortcut_affine_mod_scaled k n

/-- Every actual first return carries a canonical dyadic affine identity. -/
theorem firstReturn27_has_dyadic_affine_rule {m n : ℕ}
    (hret : FirstReturn27 m n) :
    ∃ k : ℕ, 0 < k ∧
      prefixDenominator k * m =
        prefixNumerator k (n % prefixDenominator k) * n +
          prefixShift k (n % prefixDenominator k) := by
  obtain ⟨_hn, _hm, k, hk, hhit, _hfirst⟩ := hret
  refine ⟨k, hk, ?_⟩
  have h := frontier_affine_mod_scaled k n
  rw [hhit] at h
  exact h

end AttackOnCollatz
