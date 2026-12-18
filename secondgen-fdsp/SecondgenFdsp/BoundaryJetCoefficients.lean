import FDSP2_HYPERTRANSCENDENCE.Spine.Labels
import FDSP2_HYPERTRANSCENDENCE.Spine.Weight
import FDSP2_HYPERTRANSCENDENCE.Spine.Mixed

/-!
# FDSP2 boundary-jet coefficient adapter

This module specializes the parent mixed-evaluation theorem at t = 0.
It proves the coefficient formula for the boundary Dirichlet series. It does
not transfer the parent positive-t algebraic-independence theorem to t = 0.
-/

noncomputable section

namespace Secondgen.FDSP

open NumberTheory.Frontdoor
open NumberTheory.FrontdoorSpecialisation2.Hyper

/-- The untwisted mixed-jet coefficient at the boundary parameter t=0. -/
def boundaryCoeff (b : ℕ) (c : ℕ → ℕ) (m l n : ℕ) : ℂ :=
  mixedCoeff (weightFunction b c) 0 0 m l n

/-- At t=0, the entire weight contributes its l-th Taylor coefficient. -/
theorem boundaryCoeff_eq (b : ℕ) (σ : ℝ) (c : ℕ → ℕ)
    (hb : 2 ≤ b) (hc : Admissible b σ c) (m l n : ℕ) :
    boundaryCoeff b c m l n =
      if n = 0 then 0 else
        (-Complex.log (n : ℂ)) ^ m *
          (((l.factorial : ℂ) * (coeff b c l : ℂ)) /
            (((n : ℂ) ^ 2) ^ l)) := by
  by_cases hn : n = 0
  · simp [boundaryCoeff, mixedCoeff, hn]
  · simp [boundaryCoeff, mixedCoeff, hn,
      weight_iteratedDeriv_zero hb hc l]

/-- The untwisted coefficient agrees with the boundary coefficient. -/
theorem boundaryTwistedCoeff_eq (b : ℕ) (c : ℕ → ℕ)
    (m l n : ℕ) :
    twistedCoeff untwisted (weightFunction b c) 0 0 m l n =
      boundaryCoeff b c m l n := by
  simp [twistedCoeff, untwisted, boundaryCoeff]

/-- Parent mixed evaluation, specialized to the boundary parameter t=0.
The right-half-plane hypothesis is exactly Re(s)>1. -/
theorem boundaryJet_mixed_eval (b : ℕ) (σ : ℝ) (c : ℕ → ℕ)
    (hb : 2 ≤ b) (hc : Admissible b σ c)
    (m l : ℕ) {s : ℂ} (hs : 1 < s.re) :
    iteratedDeriv m
      (fun w => iteratedDeriv l
        (transform untwisted (weightFunction b c) (w + 0)) 0) s =
      LSeries (twistedCoeff untwisted (weightFunction b c) 0 0 m l) s := by
  exact mixed_eval untwisted (weight_entire hb hc) 0 0 m l (by simpa using hs)

end Secondgen.FDSP
