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

/-- An assignment belongs to the dependent product of A exactly when
its image is contained in A. This is the reindexing predicate needed
to exchange the offset-subset and assignment sums. -/
theorem d111_mem_signed_assignments_iff
    {Q K : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype K] [DecidableEq K]
    (J : Finset K) (A : Finset {k // k ∈ J})
    (f : (Q × Bool) → {k // k ∈ J}) :
    f ∈ Fintype.piFinset (fun _ : Q × Bool => A) ↔
      d111SignedImage J f ⊆ A := by
  simp [d111SignedImage]

/-- The product of local squared Fourier sums is the product over
the signed Boolean index of the corresponding signed local sums. -/
theorem d111_local_square_eq_signed_product
    {Q K : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype K] [DecidableEq K]
    (J : Finset K) (z : Q → K → ℂ)
    (A : Finset {k // k ∈ J}) :
    (∏ q : Q,
      d111LocalFourierSum J z q A *
        star (d111LocalFourierSum J z q A))
      =
    (∏ u : Q × Bool,
      ∑ k ∈ A, d111SignedFactor (fun q x => z q x.1) u k) := by
  rw [← Fintype.prod_prod_type]
  simp [d111SignedFactor, d111LocalFourierSum]

/-- Summing a constant over all r-element extensions of I gives
the binomial multiplicity used after exchanging the two finite sums. -/
theorem d111_sum_over_extensions
    {K : Type*} [DecidableEq K]
    (J : Finset K) (I : Finset {k // k ∈ J}) (r : ℕ)
    (hIr : I.card ≤ r) (c : ℂ) :
    (∑ A ∈ (J.attach.powersetCard r).filter (I ⊆ ·), c)
      = (Nat.choose (J.card - I.card) (r - I.card) : ℂ) * c := by
  rw [Finset.sum_const, d111_count_extensions J I r hIr]
  simp

/-- Exchange the offset-set and assignment sums while retaining the
image-containment predicate. -/
theorem d111_exchange_filtered_sums
    {A F : Type*} [DecidableEq A] [DecidableEq F]
    (S : Finset A) (T : Finset F) (P : F → A → Prop)
    (g : F → ℂ) :
    (∑ a ∈ S, ∑ f ∈ T.filter (fun f => P f a), g f)
      =
    (∑ f ∈ T, ∑ a ∈ S.filter (fun a => P f a), g f) := by
  classical
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]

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
  classical
  let S : Finset (Finset {k // k ∈ J}) := J.attach.powersetCard r
  let T : Finset ((Q × Bool) → {k // k ∈ J}) := Finset.univ
  let P : ((Q × Bool) → {k // k ∈ J}) → Finset {k // k ∈ J} → Prop :=
    fun f A => d111SignedImage J f ⊆ A
  let g : ((Q × Bool) → {k // k ∈ J}) → ℂ :=
    fun f => ∏ u : Q × Bool,
      d111SignedFactor (fun q x => z q x.1) u (f u)
  have hleft :
      (∑ A ∈ S,
        ∏ q : Q, d111LocalFourierSum J z q A *
          star (d111LocalFourierSum J z q A))
      =
      ∑ A ∈ S, ∑ f ∈ T.filter (fun f => P f A), g f := by
    apply Finset.sum_congr rfl
    intro A hA
    rw [d111_local_square_eq_signed_product]
    rw [d111_signed_product_expand]
    apply Finset.sum_congr
    · ext f
      simp [T, P, d111_mem_signed_assignments_iff]
    · intro f hf
      rfl
  rw [hleft]
  rw [d111_exchange_filtered_sums S T P g]
  apply Finset.sum_congr rfl
  intro f hf
  by_cases hcard : (d111SignedImage J f).card ≤ r
  · have hcount :=
      d111_sum_over_extensions J (d111SignedImage J f) r hcard (g f)
    simpa [S, P, g, hcard, d111SignedFactor] using hcount
  · have hfilter : S.filter (fun A => P f A) = ∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro A hA
      have hsub : d111SignedImage J f ⊆ A := (Finset.mem_filter.mp hA).2
      have hle := Finset.card_le_card hsub
      have hAr : A.card = r := (Finset.mem_powersetCard.mp (Finset.mem_powersetCard.mp
        (Finset.mem_filter.mp hA).1)).2
      exact hcard (hle.trans_eq hAr)
    simp [hfilter, P, g, hcard]

end Erdos687Jacobs.Spine
