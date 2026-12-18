import FDSP2_HYPERTRANSCENDENCE.Spine.Family
import FDSN_ARITHMETICS.Spine.ArithmeticCriterion

/-!
# FDSN_ARITHMETICS — application to the FDSP2 row family

This layer records the concrete prime-row separation and germ-independence
instance to which the abstract prime-coordinate criterion is applied.
-/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.FDSNArithmetics

open NumberTheory.Frontdoor
open NumberTheory.FrontdoorSpecialisation2.Hyper

/-- The FDSP2 row family has linearly independent prime coefficient vectors. -/
theorem FDSN_ARITHMETICS_FDSP2_PRIME_ROWS
    (ω : Twist) {b : ℕ} {σ : ℝ} {c : ℕ → ℕ}
    (hb : 2 ≤ b) (hc : Admissible b σ c) :
    LinearIndependent ℂ
      (fun i (p : Nat.Primes) => twistedRow ω b c i p.val) :=
  prime_rows_independent ω hb hc

/-- The FDSP2 prime-coordinate rows are algebraically independent in the
Dirichlet-convolution algebra. This is the direct application of the
generic prime-coefficient criterion. -/
theorem FDSN_ARITHMETICS_FDSP2_ROW_ALGEBRAIC_INDEPENDENCE
    (ω : Twist) {b : ℕ} {σ : ℝ} {c : ℕ → ℕ}
    (hb : 2 ≤ b) (hc : Admissible b σ c) :
    AlgebraicIndependent ℂ (twistedRow ω b c) :=
  FDSN_ARITHMETICS_PRIME_CRITERION (twistedRow ω b c)
    (FDSN_ARITHMETICS_FDSP2_PRIME_ROWS ω hb hc)

/-- The FDSP2 row family is algebraically independent as a family of
right-half-plane analytic germs. -/
theorem FDSN_ARITHMETICS_FDSP2_GERMS
    (ω : Twist) {b : ℕ} {σ : ℝ} {c : ℕ → ℕ}
    (hb : 2 ≤ b) (hc : Admissible b σ c) :
    AlgebraicIndependent ℂ (family ω b c) :=
  family_independent ω hb hc

end NumberTheory.FrontdoorSpecialisation2.FDSNArithmetics

end
