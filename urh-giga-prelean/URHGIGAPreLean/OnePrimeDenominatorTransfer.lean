import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# One selected coefficient prime controls the full reduced denominator

This is the abstract finite-selection lemma used by the GP–AHVRPNT
one-coefficient-prime argument. It does not construct the selected prime,
the common twist, or either local estimate. Those remain arithmetic inputs.
-/

set_option autoImplicit false

namespace URHGIGAPreLean

open Finset

/-- At one selected prime the local numerator costs are strictly below the
denominator allowance, and the selected prime maximizes the normalized
denominator mass. -/
structure OnePrimeSelection (P : Type) [DecidableEq P]
    (S : Finset P)
    (s omega e E c : P → ℝ) where
  selected : P
  selected_mem : selected ∈ S
  s_pos : ∀ p ∈ S, 0 < s p
  omega_pos : ∀ p ∈ S, 0 < omega p
  ratio_max : ∀ p ∈ S, s p / omega p ≤ s selected / omega selected
  selected_local : s selected ≤ 2 * e selected + E selected
  selected_strict : 2 * e selected + E selected < omega selected
  allowance : ∀ p ∈ S, omega p = 2 * e p + E p + c p

/-- One successful local estimate at the maximizing coefficient prime
bounds every prime's contribution to the reduced denominator. -/
theorem one_prime_controls_all
    {P : Type} [DecidableEq P]
    {S : Finset P} {s omega e E c : P → ℝ}
    (H : OnePrimeSelection P S s omega e E c) :
    (∑ p ∈ S, s p) ≤ ∑ p ∈ S, (2 * e p + E p + c p) := by
  have hselectedRatio : s H.selected / omega H.selected < 1 := by
    have hlt : s H.selected < omega H.selected :=
      lt_of_le_of_lt H.selected_local H.selected_strict
    exact (div_lt_iff₀ (H.omega_pos H.selected H.selected_mem)).2
      (by simpa using hlt)
  have hpoint : ∀ p ∈ S, s p ≤ omega p := by
    intro p hp
    have hratio : s p / omega p < 1 :=
      lt_of_le_of_lt (H.ratio_max p hp) hselectedRatio
    have hlt : s p < omega p := by
      simpa using (div_lt_iff₀ (H.omega_pos p hp)).1 hratio
    exact le_of_lt hlt
  calc
    (∑ p ∈ S, s p) ≤ ∑ p ∈ S, omega p := by
      apply Finset.sum_le_sum
      intro p hp
      exact hpoint p hp
    _ = ∑ p ∈ S, (2 * e p + E p + c p) := by
      apply Finset.sum_congr rfl
      intro p hp
      exact H.allowance p hp

end URHGIGAPreLean
