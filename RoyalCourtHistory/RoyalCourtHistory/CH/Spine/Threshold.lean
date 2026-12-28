import Mathlib

/-! The ordinal successor of ω₂ crosses the maximal chain length exactly
when the continuum is ℵ₁. The successor on cardinals is a different operation. -/
set_option autoImplicit false
namespace RoyalCourtHistory.ChainCriterion
noncomputable section
open scoped Cardinal

/-- Identify the initial ordinal of the successor cardinal of ℵ₁. -/
theorem omega_two_eq :
    Ordinal.omega.{0} 2 = (Order.succ (Cardinal.aleph 1)).ord := by
  rw [Cardinal.succ_aleph, one_add_one_eq_two, Cardinal.ord_aleph]

/-- The order type ω₂ is always below or equal to the initial ordinal of 𝔠⁺. -/
theorem omega_two_le :
    Ordinal.omega.{0} 2 ≤ (Order.succ 𝔠).ord := by
  rw [omega_two_eq, Cardinal.ord_le_ord, Order.succ_le_iff, Order.lt_succ_iff]
  exact Cardinal.aleph_one_le_continuum

/-- The ordinal ω₂ + 1 fits exactly when ℵ₁ < 𝔠. -/
theorem omega_two_plus_one_le_iff :
    Ordinal.omega.{0} 2 + 1 ≤ (Order.succ 𝔠).ord ↔
      Cardinal.aleph.{0} 1 < 𝔠 := by
  rw [omega_two_eq, ← Order.succ_eq_add_one, Order.succ_le_iff,
    Cardinal.ord_lt_ord, Order.lt_succ_iff, Order.succ_le_iff]

/-- This uses only Cantor's lower bound on the continuum. -/
theorem aleph_one_lt_iff_not_ch :
    Cardinal.aleph.{0} 1 < 𝔠 ↔ ¬ (Cardinal.continuum.{0} = Cardinal.aleph 1) := by
  constructor
  · intro h he
    exact (ne_of_lt h) he.symm
  · intro h
    exact lt_of_le_of_ne Cardinal.aleph_one_le_continuum (fun he => h he.symm)

end
end RoyalCourtHistory.ChainCriterion
