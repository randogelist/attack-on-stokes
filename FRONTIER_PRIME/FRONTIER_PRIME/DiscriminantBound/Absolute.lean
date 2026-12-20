import FRONTIER_PRIME.SplittingCriterion.RationalStructure
import FRONTIER_PRIME.DiscriminantBound.Span
import FRONTIER_PRIME.DiscriminantBound.Basis
import FRONTIER_PRIME.DiscriminantBound.Integral
import FRONTIER_PRIME.DiscriminantBound.Embedding

/-! Compare the maximal order with a full-rank lattice of small
algebraic integers. The selected basis need only span over the rationals. -/

namespace FrontierPrime.DB
set_option autoImplicit false

theorem discr_of_small_span {K : Type} [Field K] [NumberField K]
    (hs : Submodule.span ℚ {x : K | IsIntegral ℤ x ∧
      ∀ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ ≤ 2} = ⊤) :
    |(NumberField.discr K : ℝ)| ≤
      ((4 : ℝ) * (Module.finrank ℚ K : ℝ)) ^ Module.finrank ℚ K := by
  obtain ⟨b, hi, hb⟩ := small_basis hs
  have he := (abs_discr_le b hi).trans (embedding_bound b hb)
  simpa only [Fintype.card_fin] using he

private theorem discr_transport (K : Type) [Field K] [NumberField K]
    {m n : ℕ} {A : Algebra ℚ K} {M : Module ℚ K}
    (sf : @Polynomial.IsSplittingField ℚ K _ _ A (kummerPolynomial m n))
    (hm : 0 < m) (hn : 0 < n) :
    |(NumberField.discr K : ℝ)| ≤
      ((4 : ℝ) * (@Module.finrank ℚ K _ _ M : ℝ)) ^ (@Module.finrank ℚ K _ _ M) := by
  rw [Subsingleton.elim M (fieldRatModule K)]
  rw [Subsingleton.elim A (fieldRatAlgebra K)] at sf
  clear A M
  letI : Polynomial.IsSplittingField ℚ K (kummerPolynomial m n) := sf
  exact discr_of_small_span (span_small (K := K) hm hn)

theorem absolute_discr {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    |(NumberField.discr (ES.KField m n) : ℝ)| ≤
      ((4 : ℝ) * (ES.degreeK m n : ℝ)) ^ ES.degreeK m n :=
  discr_transport (ES.KField m n) (M := inferInstance)
    (Polynomial.IsSplittingField.splittingField (kummerPolynomial m n)) hm hn

end FrontierPrime.DB
