import URHPivot.Spine.Transfer
import Mathlib.Data.Nat.Sqrt

/-!
Sharp reduction for a restricted group of rows. The comparison with a real
limit and the polynomial tests are proved on paper. BudgetLaw is a proposition
to be proved, not an axiom. No positivity assumption is made on general codes.
-/
set_option autoImplicit false

namespace URHConditional.Pivot

/-- Pairwise compatibility and nonnegative limiting coefficients. -/
def NonnegativeRow (c : Code) : Prop :=
  c.pole = 0 ∧
  (∀ m r : ℕ, 2 ≤ r → r ≤ m → -1 ≤ c.digit m r) ∧
  ∀ m n r : ℕ, 2 ≤ r → r ≤ m → r ≤ n →
    |(n : ℤ)^4 * c.digit m r - (m : ℤ)^4 * c.digit n r| ≤
      (m : ℤ)^4 + (n : ℤ)^4

def charge (c : Code) (n : ℕ) : ℕ :=
  ∑ r ∈ Finset.Icc 2 n, (c.digit n r - 1).toNat * Nat.sqrt (n^2 / r)

def allowance (n : ℕ) : ℚ :=
  2 * (1 - ∑ j ∈ Finset.Icc 1 n, (1 : ℚ) / ((j : ℚ) * 2^j))

def budgetAt (c : Code) (n : ℕ) : Prop :=
  (charge c n : ℚ) ≤ (n : ℚ)^5 * (c.bias : ℚ) * allowance n

def AllBudget (c : Code) : Prop := ∀ n : ℕ, 0 < n → budgetAt c n

def LateBudget (c : Code) : Prop :=
  ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ 0 < n ∧ budgetAt c n

def EveryPass (c : Code) : Prop := ∀ m : ℕ, 0 < m → Pass c m

/-- These two substantive directions are the targets of the paper proof. -/
def BudgetLaw : Prop :=
  ∀ c : Code, NonnegativeRow c →
    (Late c → AllBudget c) ∧ (LateBudget c → EveryPass c)

theorem all_late_budget {c : Code} (h : AllBudget c) : LateBudget c :=
  fun M => ⟨M+1, Nat.le_succ M, Nat.succ_pos M, h _ (Nat.succ_pos M)⟩

theorem every_late {c : Code} (h : EveryPass c) : Late c :=
  fun M => ⟨M+1, Nat.le_succ M, h _ (Nat.succ_pos M)⟩

theorem budget_equiv (law : BudgetLaw) (c : Code) (hc : NonnegativeRow c) :
    (Late c ↔ AllBudget c) ∧ (Late c ↔ LateBudget c) ∧ (Late c ↔ EveryPass c) := by
  obtain ⟨f, g⟩ := law c hc
  exact ⟨⟨f, fun h => every_late (g (all_late_budget h))⟩,
    ⟨fun h => all_late_budget (f h), fun h => every_late (g h)⟩,
    ⟨fun h => g (all_late_budget (f h)), every_late⟩⟩

theorem nonnegative_registry (law : BudgetLaw) (C : ℕ → Code)
    (hc : ∀ r, NonnegativeRow (C r)) :
    CX_PICK C ↔ ∀ r, AllBudget (C r) :=
  ⟨fun h r => (budget_equiv law _ (hc r)).1.mp (h r),
   fun h r => (budget_equiv law _ (hc r)).1.mpr (h r)⟩

end URHConditional.Pivot
