import FDSP2_HYPERTRANSCENDENCE.Spine.Family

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

/-- The FDSP2 row family is algebraically independent as a family of
right-half-plane analytic germs. -/
theorem FDSN_ARITHMETICS_FDSP2_GERMS
    (ω : Twist) {b : ℕ} {σ : ℝ} {c : ℕ → ℕ}
    (hb : 2 ≤ b) (hc : Admissible b σ c) :
    AlgebraicIndependent ℂ (family ω b c) :=
  family_independent ω hb hc

end NumberTheory.FrontdoorSpecialisation2.FDSNArithmetics

end
