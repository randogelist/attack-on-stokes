import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_COUNTABLE_POLYNOMIAL_FIBERS.«main-endpoints».Endpoint
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_COUNTABLE_POLYNOMIAL_FIBERS.supplication_01.PrefixCountability_uncompiled
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_COUNTABLE_POLYNOMIAL_FIBERS.supplication_02.DerivativeDescent_uncompiled

/-! Prepared conditional construction; no native verification is claimed. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators



theorem kx04_of_isolation_and_descent (hIso : KX03)
    (hDesc : DerivativeDescent) : KX04 := by
  intro b hb
  have h : ∀ n : ℕ, ∀ P : ComplexPolynomial, P.totalDegree = n →
      P ≠ 0 → (zeroFiber b P).Countable := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro P hn hP
      rcases hDesc P hP with ⟨a, ha, rfl⟩ | ⟨i, hi, hlt⟩
      · have he : zeroFiber b (MvPolynomial.C a) = ∅ := by
          ext c
          simp [zeroFiber, polynomialReadout, ha]
        rw [he]
        exact Set.countable_empty
      · have hsmall : (zeroFiber b (MvPolynomial.pderiv i P)).Countable :=
          ih _ (by simpa only [hn] using hlt) _ rfl hi
        apply ((kx04_regular_countable hIso b hb P).union hsmall).mono
        intro c hc
        by_cases hd : polynomialReadout (MvPolynomial.pderiv i P) c = 0
        · exact Or.inr hd
        · exact Or.inl ⟨hc, ⟨i, hd⟩⟩
  intro P hP
  exact h P.totalDegree P rfl hP

end NumberTheory.FrontdoorSpecialisation2.Kings
