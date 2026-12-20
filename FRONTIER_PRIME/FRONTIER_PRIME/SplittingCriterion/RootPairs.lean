import FRONTIER_PRIME.EffectiveSplitting.Inputs

/-! A radical has at most m images. A primitive root has exactly
φ(m) possible primitive values in this field. -/

set_option autoImplicit false

namespace FrontierPrime.SC

theorem card_of_root_pairs {K : Type} [Field K] [NumberField K] {m : ℕ}
    (hm : 0 < m) (a g : K) (ha : a ^ m = 2) (hg : IsPrimitiveRoot g m)
    (he : ∀ σ τ : K ≃ₐ[ℚ] K, σ a = τ a → σ g = τ g → σ = τ) :
    Nat.card (K ≃ₐ[ℚ] K) ≤ m * m.totient := by
  classical
  have hcount (c : K) : (Polynomial.nthRootsFinset m c).card ≤ m := by
    rw [Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots m c)
  let T := (Polynomial.nthRootsFinset m (2 : K)).product (primitiveRoots m K)
  have hmem (σ : K ≃ₐ[ℚ] K) : (σ a, σ g) ∈ T := by
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · apply (Polynomial.mem_nthRootsFinset hm _).mpr
      simpa using congrArg σ ha
    · exact (mem_primitiveRoots hm).mpr (hg.map_of_injective (f := σ) σ.injective)
  let f : (K ≃ₐ[ℚ] K) → ↥T := fun σ => ⟨(σ a, σ g), hmem σ⟩
  have hinj : Function.Injective f := by
    intro σ τ h
    have hp : (σ a, σ g) = (τ a, τ g) := congrArg Subtype.val h
    exact he σ τ (congrArg Prod.fst hp) (congrArg Prod.snd hp)
  calc
    _ ≤ Nat.card ↥T := Nat.card_le_card_of_injective f hinj
    _ = T.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ m * m.totient := by
      unfold T
      rw [Finset.card_product, hg.card_primitiveRoots]
      exact Nat.mul_le_mul_right _ (hcount 2)

end FrontierPrime.SC
