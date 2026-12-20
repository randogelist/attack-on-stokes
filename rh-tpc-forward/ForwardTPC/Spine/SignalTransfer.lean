import ForwardTPC.Spine.PositiveAbel
import ForwardTPC.Spine.DiscreteLower
import ForwardTPC.Spine.RootLoss
import ForwardTPC.Spine.RankShortcut

/-!
# From a one-sided integrated estimate to the negative part at a prime rank

A positive correction makes the unweighted triangular sums nonnegative.
The inverse logarithm makes that correction negligible after weighting.
-/

set_option autoImplicit false
noncomputable section
open Filter

namespace AttackOnTPC.RHTPC
open PositiveAbel

private theorem weighted_gap (n : ℕ) :
    logCount n - (primeCount n : ℝ) = primitive (fun j => primeLogDefect j * w j) n := by
  have hp : (primeCount n : ℝ) =
      ∑ j ∈ Finset.Icc 2 n, (if j.Prime then (1:ℝ) else 0) := by
    rw [← Finset.sum_filter]
    simp [primeCount]
  rw [hp,logCount,← Finset.sum_sub_distrib,primitive]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h2 := (Finset.mem_Icc.mp hj).1
  have hl : 0 < Real.log j := Real.log_pos (by exact_mod_cast (show 1 < j by omega))
  rw [w,primeLogDefect,mul_comm (1 - _),mul_sub,mul_one,← mul_assoc,inv_mul_cancel₀ hl.ne',
    one_mul]

theorem logSignal_eq_triangle (n : ℕ) (hn : 2 ≤ n) :
    logSignal n = tri (fun j => primeLogDefect j * w j) n := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [logSignal,tri, Finset.Icc_self,Finset.sum_singleton,weighted_gap,primitive]
    ring
  | succ n hn ih =>
    have hu : Finset.Icc 2 (n+1) = insert (n+1) (Finset.Icc 2 n) := by
      ext i
      simp only [Finset.mem_insert,Finset.mem_Icc]
      omega
    rw [tri_step _ hn,← ih,← weighted_gap]
    unfold logSignal
    rw [hu,Finset.sum_insert (by simp),add_comm]

theorem signal_with_loss (h : UpperIntegratedPsi) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 2 ≤ n → 0 ≤ logSignal n + K * rootLoss n := by
  obtain ⟨K,hK,hm⟩ := modified_nonneg_of_upper h
  refine ⟨4*K,by positivity,?_⟩
  intro n hn
  refine (positiveAbel (modifiedDefect K) hm n hn).trans_eq ?_
  rw [logSignal_eq_triangle n hn,tri,rootLoss,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [modifiedDefect,w,div_eq_mul_inv]
  ring

theorem U_small_of_upper (h : UpperIntegratedPsi) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, -(ε * (n:ℝ) * Real.sqrt n) ≤ U n := by
  obtain ⟨K,hK,hs⟩ := signal_with_loss h
  intro ε he
  have he2 := half_pos he
  obtain ⟨N,hN⟩ := exists_nat_gt ((sampleConstant / (ε/2))^2)
  filter_upwards [eventually_ge_atTop (2:ℕ), eventually_ge_atTop N,
    rootLoss_mul_small hK.le he2] with n hn hm hl
  have hb : sampleConstant / (ε/2) ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le (hN.le.trans (Nat.cast_le.mpr hm))
  have hc := mul_le_mul_of_nonneg_right ((div_le_iff₀ he2).mp hb)
    (Nat.cast_nonneg (α := ℝ) n)
  linarith only [hs n hn,hl,hc,(abs_le.mp (sample_approx n hn)).2]

theorem rank_small_of_upper (h : UpperIntegratedPsi) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      -(ε * (n:ℝ) * Real.sqrt n) ≤ D (primeCount n) :=
  rank_small_of_U_small (U_small_of_upper h)

end AttackOnTPC.RHTPC
