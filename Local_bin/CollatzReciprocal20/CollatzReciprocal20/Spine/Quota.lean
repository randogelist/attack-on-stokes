import Mathlib

/-! The integer pair-count recursion for BXM (30). -/
namespace CollatzRS20
open Finset

def pairNext (x : ℕ × ℕ) (b : Fin 3) : ℕ × ℕ :=
  (x.1 - 1, x.2 * 3^b.val)

def phaseResidue (D a : ℕ) (x : ℕ × ℕ) : ℕ :=
  (-((↑(x.2 * 2^(2*(x.1-1))) : ZMod D) * (a : ZMod D)) : ZMod D).val

def middleHit (D a : ℕ) (x : ℕ × ℕ) : ℕ :=
  if D ≤ 14 * phaseResidue D a x ∧ 14 * phaseResidue D a x ≤ 13 * D then 1 else 0

/-- Count actual bit strings, so a singleton pair counts twice. -/
def shortfall (D a : ℕ) : ℕ → ℕ → (ℕ × ℕ) → ℕ
  | 0, M, _ => if M = 0 then 0 else 1
  | d+1, M, x => ∑ b : Fin 3, (if b = 1 then 2 else 1) *
      shortfall D a d (M - middleHit D a x) (pairNext x b)

def shortCount (r a M : ℕ) : ℕ :=
  shortfall (3 * 3^r) a (9*r/10) M (9*r/10,1)

/-- Entirely integral, with no asymptotic constants to estimate. -/
def IntegerScarcity : Prop :=
  ∀ M K : ℕ, ∃ R : ℕ, ∀ r > R, ∀ a : ℕ, ¬ 3 ∣ a →
    K * shortCount r a M ≤ 4^(9*r/10)

def FixedQuota (N : ℕ) : Prop :=
  ∃ R : ℕ, ∀ r > R, ∀ a : ℕ, ¬ 3 ∣ a →
    (4 * 20^N) * shortCount r a (300*N + 140) ≤ 4^(9*r/10)

end CollatzRS20
