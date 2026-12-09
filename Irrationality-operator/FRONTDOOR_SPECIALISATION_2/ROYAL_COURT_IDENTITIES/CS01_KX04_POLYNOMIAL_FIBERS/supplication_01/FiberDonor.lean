import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_UNIFORM_POLYNOMIAL_EXCLUSION.UpstreamTarget

/-! Royal Court: prepared proof source, native verification pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.RoyalCourt

open NumberTheory.FrontdoorSpecialisation2
open NumberTheory.FrontdoorSpecialisation2.Kings
open NumberTheory.Frontdoor
open scoped Cardinal BigOperators


/-- Actual KX04 theorem term, not a new polynomial-fiber hypothesis. -/
theorem cs01_full_fibers : KX04 :=
  kx04_native (kx03_endpoint_of_bridge kx01_native kx02_native kx03_native)

theorem cs01_fullCode_injective (b : ℕ) (σ : ℝ) (hb : 2 ≤ b)
    (hs : 0 ≤ σ) (ht : σ ≤ 1) :
    Function.Injective (kx01_fullCode b σ hb hs ht) := by
  intro c d h
  apply Subtype.ext
  exact congrArg (fun z : FrontdoorCode b 1 => z.val) h

theorem cs01_code_polynomial_fiber (b : ℕ) (σ : ℝ) (hb : 2 ≤ b)
    (hs : 0 ≤ σ) (ht : σ ≤ 1) (P : ComplexPolynomial) (hP : P ≠ 0) :
    ({c : FrontdoorCode b σ |
      MvPolynomial.eval (dirichletLSeries b σ c) P = 0} :
        Set (FrontdoorCode b σ)).Countable := by
  have h := (cs01_full_fibers b hb P hP).preimage
    (cs01_fullCode_injective b σ hb hs ht)
  change ({c : FrontdoorCode b σ |
      MvPolynomial.eval (dirichletLSeries b σ c) P = 0} :
        Set (FrontdoorCode b σ)).Countable at h
  exact h

end NumberTheory.FrontdoorSpecialisation2.RoyalCourt
