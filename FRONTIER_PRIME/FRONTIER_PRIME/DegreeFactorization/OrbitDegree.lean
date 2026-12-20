import FRONTIER_PRIME.SplittingCriterion.Degree

/-! If automorphisms fixing the base field send z to every primitive root,
the minimal polynomial over the base has the full cyclotomic degree. -/

set_option autoImplicit false

namespace FrontierPrime.DF

theorem orbit_degree {L : Type} [Field L] [NumberField L] (B : IntermediateField ℚ L)
    {n : ℕ} (hn : 0 < n) (z : L) (hz : IsPrimitiveRoot z n)
    (h : ∀ w : L, IsPrimitiveRoot w n →
      ∃ σ : L ≃ₐ[ℚ] L, (∀ b ∈ B, σ b = b) ∧ σ z = w) :
    Module.finrank B (IntermediateField.adjoin B ({z} : Set L)) = n.totient := by
  have hcycl : Polynomial.aeval z (Polynomial.cyclotomic n B) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic,
      ← Polynomial.IsRoot.def]
    exact (Polynomial.isRoot_cyclotomic_iff_charZero hn).mpr hz
  have hint : IsIntegral B z :=
    ⟨Polynomial.cyclotomic n B, Polynomial.cyclotomic.monic n B, hcycl⟩
  rw [IntermediateField.adjoin.finrank hint]
  apply le_antisymm
  · calc
      _ ≤ (Polynomial.cyclotomic n B).natDegree :=
        Polynomial.natDegree_le_of_dvd (minpoly.dvd B z hcycl)
          (Polynomial.cyclotomic.monic n B).ne_zero
      _ = n.totient := Polynomial.natDegree_cyclotomic n B
  · have hsub : (primitiveRoots n L : Set L) ⊆ (minpoly B z).rootSet L := by
      intro w hw
      obtain ⟨σ, hfix, hσ⟩ := h w (isPrimitiveRoot_of_mem_primitiveRoots hw)
      let τ : L →ₐ[B] L :=
        { σ.toAlgHom.toRingHom with commutes' := fun b => hfix b b.2 }
      have hτ : τ z = w := hσ
      apply (minpoly.monic hint).mem_rootSet.mpr
      rw [← hτ]
      exact minpoly.aeval_algHom (A := ↥B) (f := τ) (x := z)
    calc
      n.totient = (primitiveRoots n L : Set L).ncard := by
        rw [Set.ncard_coe_finset, hz.card_primitiveRoots]
      _ ≤ ((minpoly B z).rootSet L).ncard :=
        Set.ncard_le_ncard hsub ((minpoly B z).rootSet_finite L)
      _ ≤ _ := Polynomial.ncard_rootSet_le (minpoly B z) L

end FrontierPrime.DF
