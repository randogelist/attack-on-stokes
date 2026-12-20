import FRONTIER_PRIME.SplittingCriterion.RationalStructure
import FRONTIER_PRIME.SplittingCriterion.Upper
import FRONTIER_PRIME.SplittingCriterion.RealRoot
import FRONTIER_PRIME.SplittingCriterion.Primitive
import FRONTIER_PRIME.SplittingCriterion.Conjugate
import FRONTIER_PRIME.SplittingCriterion.Commutator
import FRONTIER_PRIME.SplittingCriterion.Counting

/-! The splitting field of X^m - 2 has degree between m φ(m)/2 and
m φ(m). The extra linear factor in the canonical polynomial adds no root
outside the ground field. -/

namespace FrontierPrime.SC
set_option autoImplicit false

theorem degree_range (K : Type) [Field K] [NumberField K]
    {m : ℕ} [Polynomial.IsSplittingField ℚ K (kummerPolynomial m 1)]
    (hm : 0 < m) :
    m * m.totient ≤ 2 * Module.finrank ℚ K ∧ Module.finrank ℚ K ≤ m * m.totient := by
  letI : Normal ℚ K := Normal.of_isSplittingField (kummerPolynomial m 1)
  letI : IsGalois ℚ K := ⟨⟩
  have hs := (factors_split (K := K) (m := m) (n := 1) hm (by decide)).1
  obtain ⟨a,τ,ha,ht,hi⟩ := real_conjugation K hm hs
  obtain ⟨z,hz⟩ := primitive_of_radical_split hm hs
  refine ⟨?_, upper_from_radical hm a z ha hz⟩
  rw [← IsGalois.card_aut_eq_finrank]
  refine card_lower_of_moves hm a z hz hs ?_ ?_
  · intro w hw
    exact primitive_transitive hm hz hw
  · intro b hb
    obtain ⟨σ,hσ⟩ := radical_transitive hm ha hb
    obtain ⟨ρ,hρ,he⟩ := square_move hm a z ha hz.pow_eq_one τ ht hi σ
    rw [hσ] at he
    exact ⟨ρ,hρ,he⟩

private theorem degree_transport (K : Type) [Field K] [NumberField K]
    {m : ℕ} {A : Algebra ℚ K} {M : Module ℚ K}
    (sf : @Polynomial.IsSplittingField ℚ K _ _ A (kummerPolynomial m 1))
    (hm : 0 < m) :
    m * m.totient ≤ 2 * @Module.finrank ℚ K _ _ M ∧
      @Module.finrank ℚ K _ _ M ≤ m * m.totient := by
  rw [Subsingleton.elim M (fieldRatModule K)]
  rw [Subsingleton.elim A (fieldRatAlgebra K)] at sf
  clear A M
  letI : Polynomial.IsSplittingField ℚ K (kummerPolynomial m 1) := sf
  exact degree_range K hm

theorem base_degree {m : ℕ} (hm : 0 < m) :
    m * m.totient ≤ 2 * ES.degreeK m 1 ∧ ES.degreeK m 1 ≤ m * m.totient :=
  degree_transport (ES.KField m 1) (M := inferInstance)
    (Polynomial.IsSplittingField.splittingField (kummerPolynomial m 1)) hm

end FrontierPrime.SC
