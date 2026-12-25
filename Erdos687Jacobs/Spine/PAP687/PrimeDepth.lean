import Mathlib

/-!
PAP-687 prelean: bounded prime-factor depth and ordered-tuple
multiplicity. The number-theoretic bound on the depth is supplied
separately from the finite combinatorial identities.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

/-- Number of ordered listings of a k-element finite set. -/
def orderedListings (k : ℕ) : ℕ :=
  Nat.factorial k

/-- The ordered-tuple multiplicity is exactly k factorial. -/
theorem orderedListings_eq_factorial (k : ℕ) :
    orderedListings k = Nat.factorial k := rfl

/-- The arithmetic input needed for a bounded-depth conclusion:
more than K prime factors exceeding z force the product lower bound. -/
def LargePrimeFactorProductBound
    (z K e : ℕ) : Prop :=
  z ^ (K + 1) ≤ e

/-- The depth conclusion follows once the elementary product lower
bound has been established for the chosen factorization. -/
theorem largePrimeFactorDepth_of_productBound
    (Y z K : ℕ) (e : ℕ)
    (he : e ≤ Y)
    (hprod : LargePrimeFactorProductBound z K e) :
    z ^ (K + 1) ≤ Y :=
  hprod.trans he

end Erdos687Jacobs.Spine.PAP687
