import FRONTIER_PRIME.SplittingCriterion.RationalStructure
import FRONTIER_PRIME.SplittingCriterion.Kernels
import FRONTIER_PRIME.SplittingCriterion.IntegralSplit
import FRONTIER_PRIME.SplittingCriterion.PrimeCount

/-! Complete splitting for the two binomials at primes above both exponents.
The forward implication counts distinct kernels, and the reverse implication
uses a prime quotient of cardinality q. No analytic input occurs here. -/

namespace FrontierPrime.SC
open NumberField
set_option autoImplicit false

variable (K : Type) [Field K] [NumberField K] {m n q : ℕ}

theorem count_of_factors [Polynomial.IsSplittingField ℚ K (kummerPolynomial m n)]
    [IsGalois ℚ K] [Fact q.Prime] (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hmq : m < q) (hnq : n < q) (hs : ES.splitTest m n q) :
    ((Ideal.span {(q : ℤ)} : Ideal ℤ).primesOver (𝓞 K)).ncard =
      Module.finrank ℚ K := by
  obtain ⟨P,hP,hover⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 K) (Ideal.span {(q : ℤ)} : Ideal ℤ)
  letI : P.IsMaximal := hP
  letI : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  letI : CharP (𝓞 K ⧸ P) q := by
    apply ringChar.eq_iff.mp
    rw [Ideal.ringChar_quot, ← hover.over]
    simp [Ideal.absNorm_span_natCast]
  have inj := prime_assignment_injective (K := K) (Ideal.Quotient.mk P)
    hm hn hmq hnq hs
  have hcard := Nat.card_le_card_of_injective _ inj
  rw [IsGalois.card_aut_eq_finrank, Nat.card_coe_set_eq] at hcard
  exact le_antisymm (prime_count_le K q) hcard

theorem factors_of_count [Polynomial.IsSplittingField ℚ K (kummerPolynomial m n)]
    [IsGalois ℚ K] [hq : Fact q.Prime] (hm : 2 ≤ m) (hn : 1 ≤ n)
    (he : ((Ideal.span {(q : ℤ)} : Ideal ℤ).primesOver (𝓞 K)).ncard =
      Module.finrank ℚ K) :
    ES.splitTest m n q := by
  obtain ⟨f⟩ := split_hom K q he
  have hm0 : 0 < m := by omega
  obtain ⟨h₂,h₁⟩ := factors_split (K := K) (m := m) (n := n) hm0 hn
  refine ⟨hq.out, ?_, ?_⟩
  · have h := reduce_split K (d := 2) hm0 (by simpa only [Nat.cast_two] using h₂) f
    simpa only [Nat.cast_two] using h
  · have h := reduce_split K (k := n) (d := 1) hn (by simpa only [Nat.cast_one] using h₁) f
    simpa only [Nat.cast_one] using h

/-- Rational algebra and module structures on a number field are unique.
This lets the polynomial construction and the number-field API use their
own instances when computing the very same degree. -/
theorem field_criterion {A : Algebra ℚ K} {M : Module ℚ K}
    (sf : @Polynomial.IsSplittingField ℚ K _ _ A (kummerPolynomial m n))
    (hm : 2 ≤ m) (hn : 1 ≤ n) (hmq : m < q) (hnq : n < q) (hq : q.Prime) :
    ES.splitTest m n q ↔ q.Prime ∧
      ((Ideal.span {(q : ℤ)} : Ideal ℤ).primesOver (𝓞 K)).ncard =
        @Module.finrank ℚ K _ _ M := by
  rw [Subsingleton.elim M (fieldRatModule K)]
  rw [Subsingleton.elim A (fieldRatAlgebra K)] at sf
  clear A M
  letI : Polynomial.IsSplittingField ℚ K (kummerPolynomial m n) := sf
  letI : Normal ℚ K := Normal.of_isSplittingField (kummerPolynomial m n)
  letI : IsGalois ℚ K := ⟨⟩
  letI : Fact q.Prime := ⟨hq⟩
  exact ⟨fun h => ⟨hq, count_of_factors K hm hn hmq hnq h⟩,
    fun h => factors_of_count K hm hn h.2⟩

/-- The arithmetic comparison holds without coprimality, squarefreeness
or parity conditions on the exponents. -/
theorem split_iff_fullySplit (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hmq : m < q) (hnq : n < q) :
    ES.splitTest m n q ↔ ES.fullySplit m n q := by
  by_cases hq : q.Prime
  · exact field_criterion (ES.KField m n) (M := inferInstance)
      (Polynomial.IsSplittingField.splittingField (kummerPolynomial m n))
      hm hn hmq hnq hq
  · simp [ES.splitTest, ES.fullySplit, hq]

theorem criterion : ES.SplittingCriterion := by
  intro m n hm _ hn _ _ q hmq hnq _
  exact split_iff_fullySplit hm hn hmq hnq

end FrontierPrime.SC
