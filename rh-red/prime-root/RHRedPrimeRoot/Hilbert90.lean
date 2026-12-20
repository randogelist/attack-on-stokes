import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90

/-!
Cyclic Hilbert 90 by finite summation. The coefficient of the identity is
one, so linear independence makes the sum nonzero for some argument.
The norm condition closes the cycle of coefficients.
-/

namespace RHRedPrimeRoot
open Finset

set_option backward.isDefEq.respectTransparency false in
attribute [local instance] IsCyclic.commGroup in
theorem cyclicHilbert90 {K L : Type} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)] {g : Gal(L/K)}
    (hg : ∀ a, a ∈ Subgroup.zpowers g) {x : L} (hx : Algebra.norm K x = 1) :
    ∃ y : Lˣ, y / g y = x := by
  classical
  let c (i : ℕ) := ∏ j ∈ range i, (g ^ j) x
  have inj : Set.InjOn (fun i : ℕ => g ^ i) (↑(range (orderOf g)) : Set ℕ) :=
    fun _ hi _ hj e => pow_injOn_Iio_orderOf (x := g) (mem_range.mp hi) (mem_range.mp hj) e
  have c0 : c 0 = 1 := prod_range_zero _
  have cn : c (orderOf g) = 1 := by
    have h := congrArg (algebraMap K L) hx
    rw [Algebra.norm_eq_prod_automorphisms, map_one, ← IsCyclic.image_range_orderOf hg,
      prod_image inj] at h
    exact h
  have step (i : ℕ) : c (i + 1) = x * g (c i) := by
    unfold c
    rw [prod_range_succ', map_prod, mul_comm x]
    simp only [pow_zero, pow_succ', AlgEquiv.one_apply, AlgEquiv.mul_apply]
  let term (z : L) (i : ℕ) := c i * (g ^ i) z
  obtain ⟨z, hz⟩ : ∃ z, (∑ i ∈ range (orderOf g), term z i) ≠ 0 := by
    have aut : LinearIndependent L (fun f : Gal(L/K) => (f : L → L)) :=
      LinearIndependent.comp (ι' := Gal(L/K)) (linearIndependent_monoidHom L L)
        (fun f => f) (fun _ _ h => by ext; exact DFunLike.ext_iff.1 h _)
    have ind := LinearIndepOn.comp_of_image (aut.linearIndepOn _) inj
    by_contra! h
    have zero := linearIndepOn_finset_iff.mp ind c (by
      funext a
      rw [Finset.sum_apply]
      exact h a) 0 (mem_range.mpr (orderOf_pos g))
    exact one_ne_zero (c0.symm.trans zero)
  have cycle : term z (orderOf g) = term z 0 := by
    unfold term
    rw [cn, c0, pow_orderOf_eq_one, pow_zero]
  have shift (i : ℕ) : x * g (term z i) = term z (i + 1) := by
    unfold term
    rw [map_mul, step, pow_succ', AlgEquiv.mul_apply, mul_assoc]
  have hgz : g (∑ i ∈ range (orderOf g), term z i) ≠ 0 :=
    fun h => hz (g.injective (h.trans (map_zero g).symm))
  refine ⟨Units.mk0 _ hz, ?_⟩
  change (∑ i ∈ range (orderOf g), term z i) / g (∑ i ∈ range (orderOf g), term z i) = x
  rw [div_eq_iff hgz, map_sum, Finset.mul_sum]
  simp_rw [shift]
  have rot := (sum_range_succ (term z) (orderOf g)).symm.trans
    (sum_range_succ' (term z) (orderOf g))
  rw [cycle] at rot
  exact add_right_cancel rot

end RHRedPrimeRoot
