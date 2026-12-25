import Mathlib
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

/-- Exact number of r-element offset sets containing a fixed image.
This is the counting coefficient in the D111 assignment expansion. -/
theorem d111_count_extensions
    {K : Type*} [DecidableEq K]
    (J : Finset K) (I : Finset {k // k ∈ J}) (r : ℕ)
    (hIr : I.card ≤ r) :
    ((J.attach.powersetCard r).filter (I ⊆ ·)).card =
      Nat.choose (J.card - I.card) (r - I.card) := by
  have hIJ : I ⊆ J.attach := by
    intro x hx
    exact Finset.mem_attach J x
  simpa using
    (Finset.card_filter_powersetCard_subset I J.attach r hIJ hIr)

/-- A signed local factor: the Boolean coordinate selects the Fourier
factor or its complex conjugate. -/
def d111SignedFactor
    {Q K : Type*}
    (z : Q → K → ℂ) (u : Q × Bool) (k : K) : ℂ :=
  if u.2 then z u.1 k else star (z u.1 k)

/-- The product of the signed local sums expands exactly over the finite
dependent product of their common offset set. This uses the pinned
Mathlib Finset.prod_univ_sum operator. -/
theorem d111_signed_product_expand
    {Q K : Type*} [Fintype (Q × Bool)] [DecidableEq (Q × Bool)]
    [Fintype K] [DecidableEq K]
    (A : Finset K) (z : Q → K → ℂ) :
    (∏ u : Q × Bool, ∑ k ∈ A, d111SignedFactor z u k)
      =
    (∑ f ∈ Fintype.piFinset (fun _ : Q × Bool => A),
      ∏ u : Q × Bool, d111SignedFactor z u (f u)) := by
  simpa using
    (Finset.prod_univ_sum
      (t := fun _ : Q × Bool => A)
      (f := fun u k => d111SignedFactor z u k))


end Erdos687Jacobs.Spine
