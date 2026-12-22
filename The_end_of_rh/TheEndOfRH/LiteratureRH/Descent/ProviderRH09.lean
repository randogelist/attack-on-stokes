import TheEndOfRH.LiteratureRH.Descent.CanonicalProviders
import Mathlib.NumberTheory.LSeries.Nonvanishing

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.ProviderRH09
open LanglandsAssembly CanonicalProviders DirichletCharacter

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}

theorem rightNonzero (χ : DirichletCharacter ℂ N) (s : ℂ)
    (hs : 1 ≤ s.re) (h1 : s ≠ 1 ∨ χ ≠ 1) :
    completedLFunction χ s ≠ 0 := by
  have hn := LFunction_ne_zero_of_one_le_re χ (h1.elim Or.inr Or.inl) hs
  have h0 : s ≠ 0 := by intro h; subst s; norm_num at hs
  intro hz
  apply hn
  rw [LFunction_eq_completed_div_gammaFactor χ s (.inl h0), hz, zero_div]

theorem support (hp : IsPrimitive χ) (s : ℂ)
    (h0 : s ≠ 0 ∨ N ≠ 1) (h1 : s ≠ 1 ∨ χ ≠ 1)
    (hz : completedLFunction χ s = 0) :
    InCriticalStrip s ∧ LFunction χ s = 0 := by
  have hi : s.re < 1 := lt_of_not_ge (fun h => rightNonzero χ s h h1 hz)
  have lo : 0 < s.re := by
    by_contra! h
    have hp' : IsPrimitive χ⁻¹ := by
      rw [isPrimitive_def, conductor_inv]
      exact hp
    have h1' : 1 - s ≠ 1 ∨ χ⁻¹ ≠ 1 := by
      rcases h0 with h0 | hN
      · exact .inl (by intro he; apply h0; linear_combination -1 * he)
      · right
        intro he
        rw [isPrimitive_def, he, conductor_one] at hp'
        exact hN hp'.symm
    apply rightNonzero χ⁻¹ (1 - s) (by simp only [Complex.sub_re, Complex.one_re]; linarith) h1'
    rw [hp'.completedLFunction_one_sub, inv_inv, hz, mul_zero]
  exact ⟨⟨lo, hi⟩, by rw [LFunction_eq_completed_div_gammaFactor χ s h0, hz, zero_div]⟩

def completed (D : PrimitiveDirichletFactor) : ℂ → ℂ :=
  letI := D.nonzero
  completedLFunction D.character

def family : CompletedFamily where
  Object := PrimitiveDirichletFactor
  value := completed
  regular := fun D s => (s ≠ 0 ∨ D.modulus ≠ 1) ∧ (s ≠ 1 ∨ D.character ≠ 1)
  weight := fun _ => 0
  regular_analytic := by
    intro D s hs
    letI := D.nonzero
    exact differentiableAt_completedLFunction D.character s hs.1 hs.2
  nonzero := by
    intro D
    letI := D.nonzero
    exact ⟨2, ⟨.inl (by norm_num), .inl (by norm_num)⟩,
      rightNonzero D.character 2 (by norm_num) (.inl (by norm_num))⟩

theorem provider (F : RHFamilyData) : UnitaryCover (root F) family := by
  refine ⟨⟨?_, ?_⟩, fun _ => rfl⟩
  · exact ⟨(⟨1, inferInstance, 1, isPrimitive_one_level_one⟩ : PrimitiveDirichletFactor)⟩
  · intro D s hr hz
    change PrimitiveDirichletFactor at D
    letI := D.nonzero
    have h := support D.primitive s hr.1 hr.2 hz
    change ∃ M : (root F).Object, (root F).nontrivialZero M (s - ((0 / 2 : ℝ) : ℂ))
    rw [zero_div, Complex.ofReal_zero, sub_zero]
    exact dirichlet F D s h

#print axioms support
#print axioms provider
end TheEndOfRH.LiteratureRH.Descent.ProviderRH09
