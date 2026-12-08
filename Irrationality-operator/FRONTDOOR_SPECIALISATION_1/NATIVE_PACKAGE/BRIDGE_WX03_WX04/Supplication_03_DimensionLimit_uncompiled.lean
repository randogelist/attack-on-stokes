import FRONTDOOR_SPECIALISATION_1.NATIVE_PACKAGE.BRIDGE_WX03_WX04.Supplication_02_RankLower_uncompiled

/-!
WX03 supplication_03: dimension divergence along the fixed-prime sequence.

Moved from the existing derived bridge without changing its proof bodies
or declaration names. Prepared source; not Lean-verified.
-/

noncomputable section

open Filter
open scoped Topology

namespace NumberTheory.FrontdoorSpecialisation1

/-- The dimension tends to infinity: compare it with the positive linear
function 7 κₚ n, then use the standard atTop filter lemmas. -/
theorem fixedPrimeDimension_tendsto
    (P : PrimeFamily) (W1 : WX_PADIC_RESIDUE_MAP P)
    (W2 : WX_KREIN_PADIC_INTERSECTION P W1)
    (p : PrimeIndex P) :
    Tendsto
      (fun n => W2.dimension p (fixedPrimeTruncation P W1 W2 p n))
      atTop atTop := by
  have hlinear :
      Tendsto (fun n : ℕ => (7 * W2.kappa p) * (n : ℝ)) atTop atTop := by
    exact tendsto_natCast_atTop_atTop.const_mul_atTop
      (by positivity : 0 < (7 : ℝ) * W2.kappa p)
  have hreal :
      Tendsto
        (fun n : ℕ =>
          (W2.dimension p (fixedPrimeTruncation P W1 W2 p n) : ℝ))
        atTop atTop := by
    apply Filter.tendsto_atTop_mono
      (f := fun n : ℕ => (7 * W2.kappa p) * (n : ℝ))
    · intro n
      have hscale :
          (7 * W2.kappa p) * (n : ℝ) ≤
            W2.kappa p * ((7 * (n + 1) : ℕ) : ℝ) := by
        calc
          (7 * W2.kappa p) * (n : ℝ) =
              W2.kappa p * ((7 * n : ℕ) : ℝ) := by
                push_cast
                ring
          _ ≤ W2.kappa p * ((7 * (n + 1) : ℕ) : ℝ) := by
            apply mul_le_mul_of_nonneg_left
            · exact_mod_cast Nat.mul_le_mul_left 7 (Nat.le_succ n)
            · exact (W2.kappa_pos p).le
      exact hscale.trans (fixedPrimeRankLower P W1 W2 p n)
    · exact hlinear
  refine Filter.tendsto_atTop.2 ?_
  intro N
  filter_upwards [hreal.eventually_ge_atTop (N : ℝ)] with n hn
  exact_mod_cast hn

end NumberTheory.FrontdoorSpecialisation1
