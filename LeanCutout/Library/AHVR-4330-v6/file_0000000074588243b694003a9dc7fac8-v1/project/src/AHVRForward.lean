import AHVRHadamard
import AHVRAssembly
import AHVRCharacterReflection

namespace AHVR

variable {N : ℕ} [NeZero N]

/-- The remaining arithmetic supply consists of a regularized expansion
for each primitive nonprincipal completion, over a fixed family of ordinates. -/
def NonprincipalDivisorSupply : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive → χ ≠ 1 →
    ∃ (ι : Type) (γ : ι → ℝ), HasRegularizedExpansion (characterResponse χ) γ

theorem poissonIdentity_of_characterExpansion {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) {ι : Type*} {γ : ι → ℝ}
    (h : HasRegularizedExpansion (characterResponse χ) γ) : PoissonIdentity χ γ := by
  intro τ a ha
  exact poisson_hasSum_of_regularizedExpansion h (Character.logDerivative_reflection χ hχ) τ a ha

theorem primitive_poisson_of_nonprincipal_expansions (h : NonprincipalDivisorSupply)
    (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) :
    ∃ (ι : Type) (γ : ι → ℝ), PoissonIdentity χ γ := by
  classical
  by_cases h1 : χ = 1
  · subst χ
    have hN : N = 1 := by
      have hc := (DirichletCharacter.isPrimitive_def _).mp hχ
      rw [DirichletCharacter.conductor_one] at hc
      exact hc.symm
    subst N
    exact ⟨_, xiOrdinate, principal_poisson_identity⟩
  · obtain ⟨ι, γ, hγ⟩ := h N χ hχ h1
    exact ⟨ι, γ, poissonIdentity_of_characterExpansion hχ hγ⟩

theorem primitive_diagonal_law_of_nonprincipal_expansions
    (h : NonprincipalDivisorSupply) : PrimitiveDiagonalLaw := by
  intro N _ χ hχ
  obtain ⟨ι, γ, hγ⟩ := primitive_poisson_of_nonprincipal_expansions h χ hχ
  exact ⟨ι, γ, spectrum_summable_of_poisson hγ, amplitude_eq_product_of_poisson hγ⟩

end AHVR
