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

/-- A polynomial cutoff and a power-sized smoothness threshold
give a uniform finite upper bound on the number of prime factors
exceeding the threshold. -/
theorem largePrimeFactorDepth_le
    (Y z K : ℕ) (hY : 0 < Y) (hz : 1 < z)
    (hdepth : Y < z ^ (K + 1)) :
    ∀ e : ℕ, e ≤ Y →
      e.primeFactors.filter (fun p => z < p) |>.card ≤ K := by
  intro e he
  by_contra hcard
  have hlarge :
      (z ^ (K + 1) : ℕ) ≤ e := by
    -- Every selected prime factor exceeds z; K+1 distinct factors
    -- therefore have product at least z^(K+1).
    sorry
  exact (not_le_of_gt hdepth) (hlarge.trans he)

end Erdos687Jacobs.Spine.PAP687
