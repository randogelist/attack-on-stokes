import Mathlib

/-! Cardinal arithmetic for projections between successive Royal Courts. -/

set_option autoImplicit false

namespace RoyalCourtContinuum.Projection

open scoped Cardinal

universe u

/-- Compare the double power set at κ with the power set at its successor. -/
def Step (κ : Cardinal.{u}) : Prop :=
  (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ κ) ≤
    (2 : Cardinal.{u}) ^ (Order.succ κ)

theorem step_iff_eq (κ : Cardinal.{u}) :
    Step κ ↔ (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ κ) =
      (2 : Cardinal.{u}) ^ (Order.succ κ) := by
  unfold Step
  constructor
  · intro h
    exact le_antisymm h
      (Cardinal.power_le_power_left two_ne_zero (Order.succ_le_iff.mpr (Cardinal.cantor κ)))
  · intro h
    exact h.le

theorem step_of_gch {κ : Cardinal.{u}}
    (h : (2 : Cardinal.{u}) ^ κ = Order.succ κ) : Step κ := by
  apply (step_iff_eq κ).mpr
  exact congrArg (fun c : Cardinal.{u} => (2 : Cardinal.{u}) ^ c) h

theorem strict_of_step {κ : Cardinal.{u}} (h : Step κ) :
    (2 : Cardinal.{u}) ^ κ < (2 : Cardinal.{u}) ^ (Order.succ κ) := by
  unfold Step at h
  exact lt_of_lt_of_le (Cardinal.cantor ((2 : Cardinal.{u}) ^ κ)) h

theorem gch_of_step_and_strict {κ : Cardinal.{u}} (h : Step κ)
    (hs : (2 : Cardinal.{u}) ^ (Order.succ κ) <
      (2 : Cardinal.{u}) ^ (Order.succ (Order.succ κ))) :
    (2 : Cardinal.{u}) ^ κ = Order.succ κ := by
  unfold Step at h
  refine le_antisymm ?_ (Order.succ_le_iff.mpr (Cardinal.cantor κ))
  by_contra hn
  have he : Order.succ (Order.succ κ) ≤ (2 : Cardinal.{u}) ^ κ :=
    Order.succ_le_iff.mpr (lt_of_not_ge hn)
  have hp : (2 : Cardinal.{u}) ^ (Order.succ (Order.succ κ)) ≤
      (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ κ) :=
    Cardinal.power_le_power_left two_ne_zero he
  exact (not_le_of_gt hs) (hp.trans h)

theorem gch_of_adjacent {κ : Cardinal.{u}} (h : Step κ) (h' : Step (Order.succ κ)) :
    (2 : Cardinal.{u}) ^ κ = Order.succ κ :=
  gch_of_step_and_strict h (strict_of_step h')

end RoyalCourtContinuum.Projection
