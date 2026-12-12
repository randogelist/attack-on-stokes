import OddZeta.Uniform10r3.Spine.Hankel

/-! Cayley-Hamilton in ℝ[X]/(P) supplies the relation for a polynomial
change of variable, with no assumption that P is squarefree or irreducible. -/
noncomputable section
namespace UniformOddZeta
open Polynomial

theorem composition_relation (P B : Polynomial ℝ) (hp : P ≠ 0) :
    ∃ G : Polynomial ℝ, G.Monic ∧ G.natDegree = P.natDegree ∧ P ∣ G.comp B := by
  letI : Module.Finite ℝ (AdjoinRoot P) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hp).basis
  let β := aeval (AdjoinRoot.root P) B
  let φ := Algebra.lmul ℝ (AdjoinRoot P) β
  refine ⟨φ.charpoly, φ.charpoly_monic, ?_, ?_⟩
  · rw [LinearMap.charpoly_natDegree, (AdjoinRoot.powerBasis hp).finrank]
    exact AdjoinRoot.powerBasis_dim hp
  · apply AdjoinRoot.mk_eq_zero.mp
    rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_comp]
    exact Algebra.aeval_self_charpoly_lmul (R := ℝ) β

/-- It suffices to test each polynomial of degree strictly below deg P.
This includes the constant-annihilator case even though natDegree 0 = 0. -/
theorem all_composition_tests (L : Polynomial ℝ →ₗ[ℝ] ℝ) (P A B : Polynomial ℝ)
    (hp : P ≠ 0) (ha : ∀ Q : Polynomial ℝ, L (P * Q) = 0)
    (ht : ∀ H : Polynomial ℝ, H.natDegree < P.natDegree → L (A * H.comp B) = 0)
    (H : Polynomial ℝ) : L (A * H.comp B) = 0 := by
  obtain ⟨G, hG, hdeg, K, hK⟩ := composition_relation P B hp
  have hr : L (A * (H %ₘ G).comp B) = 0 := by
    by_cases hz : H %ₘ G = 0
    · simp [hz]
    · apply ht
      rw [← hdeg]
      exact Polynomial.natDegree_lt_natDegree hz (degree_modByMonic_lt H hG)
  have he : A * H.comp B =
      A * (H %ₘ G).comp B + P * (A * K * (H /ₘ G).comp B) := by
    conv_lhs => rw [← Polynomial.modByMonic_add_div H G]
    rw [Polynomial.add_comp, Polynomial.mul_comp, hK]
    ring
  rw [he, map_add, hr, ha, add_zero]

end UniformOddZeta
