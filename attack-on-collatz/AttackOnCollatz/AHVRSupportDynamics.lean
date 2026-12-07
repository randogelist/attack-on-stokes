import AttackOnCollatz.AHVRSupportRate
import AttackOnCollatz.MinimumCoupling

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Dynamical semantics for the AHVRPNT / Mazur support spine

This module removes two routine logical gaps from the support package:

* for positive starts, `orbitMinimum n = 1` is equivalent to an actual finite
  shortcut iterate reaching `1`;
* under the explicit Mazur density gap and the existing total-variation
  estimate, Collatz is equivalent to cofinal zero bad-prime support.

No density, variance, pole-share, or moving-H2 provider is introduced here.
-/

/-- The shortcut step preserves positivity. -/
theorem step_pos_of_pos {n : ℕ} (hn : 0 < n) : 0 < step n := by
  unfold step
  split <;> omega

/-- Every finite shortcut iterate of a positive start remains positive. -/
theorem iterate_pos_of_pos (t n : ℕ) (hn : 0 < n) :
    0 < iterate t n := by
  induction t generalizing n with
  | zero => simpa [iterate] using hn
  | succ t ih =>
      change 0 < iterate t (step n)
      exact ih (step n) (step_pos_of_pos hn)

/-- The actual infinite orbit minimum of a positive start is positive. -/
theorem orbitMinimum_pos_of_pos {n : ℕ} (hn : 0 < n) :
    0 < orbitMinimum n := by
  obtain ⟨t, ht⟩ := orbitMinimum_attained n
  rw [← ht]
  exact iterate_pos_of_pos t n hn

/-- For positive starts, minimum one is exactly finite reachability of one. -/
theorem orbitMinimum_eq_one_iff_reaches_one {n : ℕ} (hn : 0 < n) :
    orbitMinimum n = 1 ↔ ∃ t : ℕ, iterate t n = 1 := by
  constructor
  · intro hmin
    obtain ⟨t, ht⟩ := orbitMinimum_attained n
    exact ⟨t, ht.trans hmin⟩
  · rintro ⟨t, ht⟩
    have hle : orbitMinimum n ≤ 1 := by
      calc
        orbitMinimum n ≤ iterate t n := orbitMinimum_le_iterate t n
        _ = 1 := ht
    have hpos : 0 < orbitMinimum n := orbitMinimum_pos_of_pos hn
    omega

/-- Literal finite-hit formulation of the shortcut Collatz statement. -/
def ShortcutCollatzReachability : Prop :=
  ∀ n : ℕ, 0 < n → ∃ t : ℕ, iterate t n = 1

/-- The orbit-minimum and finite-hit formulations are definitionally aligned
through the attained minimum. -/
theorem orbitMinimumCollatz_iff_shortcutReachability :
    OrbitMinimumCollatz ↔ ShortcutCollatzReachability := by
  constructor
  · intro h n hn
    exact (orbitMinimum_eq_one_iff_reaches_one hn).mp (h n hn)
  · intro h n hn
    exact (orbitMinimum_eq_one_iff_reaches_one hn).mpr (h n hn)

/-- Under Mazur's bad-density gap and the existing total-variation estimate,
cofinal zero bad-prime support is exactly the shortcut Collatz statement. -/
theorem orbitMinimumCollatz_iff_primeBadSupportCofinalZero
    (hMazur : MazurBadDensityGap)
    (hTV : TotalVariationBound) :
    OrbitMinimumCollatz ↔ PrimeBadSupportCofinalZero := by
  constructor
  · exact primeBadSupportCofinalZero_of_collatz
  · exact orbitMinimumCollatz_of_prime_bad_support hMazur
      native_collatzRateAbsorption hTV

/-- AHVRPNT-facing exact equivalence: the existing one-input variance receiver
supplies the total-variation estimate, leaving only Mazur's density gap. -/
theorem AHVRPNT_ORBIT_MINIMUM_COLLATZ_IFF_PRIME_BAD_SUPPORT
    (hMazur : MazurBadDensityGap)
    (hVariance : FixedWindowVarianceRate) :
    OrbitMinimumCollatz ↔ PrimeBadSupportCofinalZero :=
  orbitMinimumCollatz_iff_primeBadSupportCofinalZero hMazur
    (AHVRPNT_COLLATZ_TOTAL_VARIATION_one_input hVariance)

/-- Finite reachability version of the same AHVRPNT/Mazur equivalence. -/
theorem AHVRPNT_SHORTCUT_REACHABILITY_IFF_PRIME_BAD_SUPPORT
    (hMazur : MazurBadDensityGap)
    (hVariance : FixedWindowVarianceRate) :
    ShortcutCollatzReachability ↔ PrimeBadSupportCofinalZero := by
  constructor
  · intro hReach
    have hMinimum : OrbitMinimumCollatz :=
      orbitMinimumCollatz_iff_shortcutReachability.mpr hReach
    exact (AHVRPNT_ORBIT_MINIMUM_COLLATZ_IFF_PRIME_BAD_SUPPORT
      hMazur hVariance).mp hMinimum
  · intro hPrime
    have hMinimum : OrbitMinimumCollatz :=
      (AHVRPNT_ORBIT_MINIMUM_COLLATZ_IFF_PRIME_BAD_SUPPORT
        hMazur hVariance).mpr hPrime
    exact orbitMinimumCollatz_iff_shortcutReachability.mp hMinimum

end AttackOnCollatz
