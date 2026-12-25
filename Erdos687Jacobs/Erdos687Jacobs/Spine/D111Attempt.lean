import Erdos687Jacobs.Spine.D90Attempt

open scoped BigOperators

namespace Erdos687Jacobs.Spine

/-- The local Fourier sum over an offset subset of the finite window J. -/
def d111LocalFourierSum
    {Q K : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq K]
    (J : Finset K) (z : Q → K → ℂ) (q : Q)
    (A : Finset {k // k ∈ J}) : ℂ :=
  ∑ k ∈ A, z q k.1

/-- The image of a signed prime-indexed assignment. The Boolean coordinate
selects the positive or conjugate local Fourier factor. -/
def d111SignedImage
    {Q K : Type*} [Fintype Q] [DecidableEq Q] [Fintype K] [DecidableEq K]
    (J : Finset K) (f : (Q × Bool) → {k // k ∈ J}) :
    Finset {k // k ∈ J} :=
  Finset.univ.image f

/-- Exact cross-prime second-moment expansion. The left side averages the
product of local squared Fourier sums over all r-element offset subsets.
The right side expands into signed assignments, grouped by their image;
the binomial coefficient counts the offset subsets containing that image.

This is the finite D111 identity. Its proof is deliberately left as the
single formalization task for the assigned Leaner-02 attempt. -/
theorem d111_cross_prime_moment_expand
    {Q K : Type*} [Fintype Q] [DecidableEq Q] [Fintype K] [DecidableEq K]
    (J : Finset K) (z : Q → K → ℂ) (r : ℕ) :
    (∑ A ∈ J.attach.powersetCard r,
      ∏ q ∈ (Finset.univ : Finset Q),
        d111LocalFourierSum J z q A *
          star (d111LocalFourierSum J z q A))
    =
    (∑ f ∈ (Finset.univ :
        Finset ((Q × Bool) → {k // k ∈ J})),
      if (d111SignedImage J f).card ≤ r then
        (Nat.choose (J.card - (d111SignedImage J f).card)
          (r - (d111SignedImage J f).card) : ℂ) *
          ∏ u ∈ (Finset.univ : Finset (Q × Bool)),
            if u.2 then z u.1 (f u).1
            else star (z u.1 (f u).1)
      else 0) := by
  sorry

end Erdos687Jacobs.Spine
