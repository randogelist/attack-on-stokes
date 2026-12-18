import FDSP2_HYPERTRANSCENDENCE.Spine.PrimeCriterion

/-!
# FDSN_ARITHMETICS — prime-coefficient independence criterion

This is the generic algebraic core: linear independence of the prime
coefficient vectors forces algebraic independence in the Dirichlet-convolution
algebra.
-/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.FDSNArithmetics

open NumberTheory.FrontdoorSpecialisation2.Hyper

/-- Prime-coordinate criterion for algebraic independence of arithmetic
functions under Dirichlet convolution. -/
theorem FDSN_ARITHMETICS_PRIME_CRITERION
    {ι : Type*} (f : ι → ArithmeticFunction ℂ)
    (h : LinearIndependent ℂ (fun i (p : Nat.Primes) => f i p.val)) :
    AlgebraicIndependent ℂ f :=
  algebraicIndependent_of_primeCoefficients f h

end NumberTheory.FrontdoorSpecialisation2.FDSNArithmetics

end
