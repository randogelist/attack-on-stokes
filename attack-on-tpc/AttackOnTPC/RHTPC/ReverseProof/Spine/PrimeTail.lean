import AttackOnTPC.RHTPC.ReverseProof.Spine.MellinDifference
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LSeries.Deriv

/-!
# Higher prime powers in the logarithmic derivative

The sum of the coefficient norms is precisely Chebyshev's ψ(N) − θ(N).
Its square-root estimate puts the abscissa of absolute convergence at most
one half, including for nonreal Mellin arguments.
-/

set_option autoImplicit false
noncomputable section
open Filter Asymptotics

namespace AttackOnTPC.RHTPC

def higherMangoldt (n : ℕ) : ℂ :=
  if n.Prime then 0 else (ArithmeticFunction.vonMangoldt n : ℂ)

theorem higher_partial (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, ‖higherMangoldt n‖) =
      Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ) := by
  have he : Finset.Icc 1 N = Finset.Ioc 0 N := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [he, Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hp : n.Prime
  · simp [higherMangoldt,hp]
  · rw [higherMangoldt, if_neg hp, if_pos hp, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

theorem higher_summable {s : ℂ} (hs : 1/2 < s.re) :
    LSeriesSummable higherMangoldt s := by
  refine LSeriesSummable_of_sum_norm_bigO ?_ (by norm_num : (0:ℝ) ≤ 1/2) hs
  simp_rw [higher_partial, ← Real.sqrt_eq_rpow]
  exact Chebyshev.isBigO_psi_sub_theta_sqrt.comp_tendsto
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)

theorem higher_analytic {s : ℂ} (hs : 1/2 < s.re) :
    AnalyticAt ℂ (LSeries higherMangoldt) s := by
  have hab : LSeries.abscissaOfAbsConv higherMangoldt ≤ ((1/2 : ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
      higher_summable (s := (y:ℂ)) hy
  exact LSeries_analyticOnNhd higherMangoldt s (hab.trans_lt (EReal.coe_lt_coe_iff.mpr hs))

end AttackOnTPC.RHTPC
