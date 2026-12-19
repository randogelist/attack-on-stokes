import OZDI_FIXED_PAIR_RECOVERY.Spine.Fields
import OZDI_FIXED_PAIR_RECOVERY.Spine.Fixed

/-! No continuous-action assumption. An automorphism fixing the two
tails changes each list of Taylor coefficients by a polynomial. -/

noncomputable section
namespace OZDI.FixedPair
open Polynomial

def Changes (σ : ℂ ≃+* ℂ) (F : ℕ → ℂ) (P : Polynomial ℂ) : Prop :=
  ∀ i : ℕ, σ (F i) = F i + P.coeff i

theorem finite_change (σ : ℂ ≃+* ℂ) (F : ℕ → ℂ) (u : ℕ)
    (hu : ∀ i, u ≤ i → σ (F i) = F i) :
    ∃ P : Polynomial ℂ, Changes σ F P := by
  refine ⟨∑ j ∈ Finset.range u, monomial j (σ (F j) - F j), ?_⟩
  intro i
  rw [finsetSum_coeff]
  by_cases hi : i < u
  · simp [coeff_monomial, Finset.mem_range, hi] <;> ring
  · have hh := hu i (le_of_not_gt hi)
    simp [coeff_monomial, Finset.mem_range, hi, hh]

def Rigid (k : ℕ) : Prop :=
  ∀ (σ : ℂ ≃+* ℂ) (U V : Polynomial ℂ),
    Changes σ (A k) U → Changes σ (B k) V → U = 0 ∧ V = 0

/-- Passage to the inverse automorphism preserves finite perturbations. -/
theorem inverse_change (σ : ℂ ≃+* ℂ) (F : ℕ → ℂ) (P : Polynomial ℂ)
    (h : Changes σ F P) : ∃ Q : Polynomial ℂ, Changes σ.symm F Q := by
  refine finite_change σ.symm F (P.natDegree + 1) ?_
  intro i hi
  have hh := h i
  rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < i by omega), add_zero] at hh
  apply σ.injective
  rw [σ.apply_symm_apply, hh]

theorem tails_of_rigid (k u v : ℕ) (h : Rigid k) :
    tailField k u v = tailField k 0 1 := by
  let K := tailField k u v
  have hf (σ : ℂ ≃+* ℂ) (hσ : ∀ z : ℂ, z ∈ K → σ z = z) :
      (∀ i, σ (A k i) = A k i) ∧ (∀ i, σ (B k i) = B k i) := by
    obtain ⟨U,hU⟩ := finite_change σ (A k) u
      (fun i hi => hσ _ (A_mem K k i (pos_mem k u v i hi)))
    obtain ⟨V,hV⟩ := finite_change σ (B k) v
      (fun i hi => hσ _ (B_mem K k i (neg_mem k u v i (by omega))))
    obtain ⟨hu,hv⟩ := h σ U V hU hV
    exact ⟨fun i => by simpa [hu] using hU i, fun i => by simpa [hv] using hV i⟩
  apply le_antisymm (tail_le k u v)
  apply Subfield.closure_le.mpr
  rintro z (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩)
  · exact pos_of_A K k i (mem_of_fixed K _ (fun σ hσ => (hf σ hσ).1 i))
  · exact neg_of_B K k i (mem_of_fixed K _ (fun σ hσ => (hf σ hσ).2 i))

end OZDI.FixedPair
