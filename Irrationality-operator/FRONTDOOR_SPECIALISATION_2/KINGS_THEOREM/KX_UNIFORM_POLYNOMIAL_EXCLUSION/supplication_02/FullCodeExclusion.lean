import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_UNIFORM_POLYNOMIAL_EXCLUSION.«main-endpoints».Endpoint
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_COUNTABLE_POLYNOMIAL_FIBERS.CONDITIONAL_SUB_PACKAGE_MAIN
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_UNIFORM_POLYNOMIAL_EXCLUSION.supplication_01.PolynomialCountability

/-! Stable KX conditional interface. Detailed proof candidates remain separate.
Source preparation is not a native work pass. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

/-- Countable polynomial fibers supply exactly the full-code condition.
Unlike the previous receiver, this stops before real-parameter transfer. -/
theorem kx05_full_code_exclusion (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (hFib : KX04) : KX05Endpoint K := by
  classical
  letI : Countable (MvPolynomial DirichletLIndex K) := kx05_polynomial_countable K
  intro b hb
  let Bad : Set (FullCode b) :=
    ⋃ p : {p : MvPolynomial DirichletLIndex K // p ≠ 0},
      zeroFiber b (MvPolynomial.map (algebraMap K ℂ) p.val)
  have hBad : Bad.Countable := by
    dsimp [Bad]
    exact Set.countable_iUnion (fun p =>
      hFib b hb _ (kx05_coefficient_map_ne_zero K p.val p.property))
  refine ⟨Bad, hBad, ?_⟩
  intro c hc
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hne
  apply hc
  apply Set.mem_iUnion.mpr
  refine ⟨⟨P, hne⟩, ?_⟩
  change MvPolynomial.eval (dirichletLSeries b 1 c)
    (MvPolynomial.map (algebraMap K ℂ) P) = 0
  rw [MvPolynomial.eval_map]
  exact hP

end NumberTheory.FrontdoorSpecialisation2.Kings
