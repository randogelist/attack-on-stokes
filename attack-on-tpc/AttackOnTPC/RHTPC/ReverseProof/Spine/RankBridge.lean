import AttackOnTPC.RHTPC.ReverseProof.Spine.AbelDifference
import AttackOnTPC.RHTPC.ReverseProof.Spine.AbelRemainder
import AttackOnTPC.RHTPC.ReverseProof.Spine.MainDerivative
import AttackOnTPC.RHTPC.ReverseProof.Spine.PacketDerivative

/-!
# Two exact Abel steps

The first partial sum of the prime main term is ΔU minus a bounded
rounding error. The second partial sum of ΔU is precisely U. Only the
two Taylor errors and one bounded-coefficient L-series need continuation.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace AttackOnTPC.RHTPC

def rankDelta (n : ℕ) : ℂ := (U n : ℂ) - (U (n-1) : ℂ)
def rankRound (n : ℕ) : ℂ := (mellinError n : ℂ)
def rankLinear : ℕ → ℂ := rankDelta - rankRound

theorem rankLinear_step (n : ℕ) (hn : 1 ≤ n) :
    primeMain n = rankLinear n - rankLinear (n-1) := by
  by_cases hn' : 2 ≤ n
  · have h := congrArg Complex.ofReal (mellin_second_difference hn')
    simp only [Complex.ofReal_sub, Complex.ofReal_add] at h
    unfold rankLinear rankDelta rankRound primeMain
    simp only [Pi.sub_apply, show n-1-1 = n-2 by omega]
    linear_combination -h
  · have he : n = 1 := by omega
    subst n
    simp [primeMain,mellinMain,rankLinear,rankDelta,rankRound,mellinError,U,C,logCount,
      Nat.not_prime_one]

theorem rankLinear_zero : rankLinear 0 = 0 := by
  simp [rankLinear,rankDelta,rankRound,mellinError,C,logCount]

theorem rankU_zero : (U 0 : ℂ) = 0 := by simp [U]

theorem rankDelta_bound (n : ℕ) (_hn : 1 ≤ n) :
    ‖rankDelta n‖ ≤ mellinLinearConstant * (n:ℝ)^1 := by
  rw [rankDelta, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, pow_one]
  exact mellin_first_difference_bound n

theorem rankU_bound (n : ℕ) (_hn : 1 ≤ n) :
    ‖(U n : ℂ)‖ ≤ mellinLinearConstant * (n:ℝ)^2 := by
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact mellin_quadratic_bound n

theorem rankRound_bound (n : ℕ) : ‖rankRound n‖ ≤ sampleConstant := by
  rw [rankRound,Complex.norm_real,Real.norm_eq_abs]
  exact mellinError_bound n

theorem rankLinear_bound (n : ℕ) (hn : 1 ≤ n) :
    ‖rankLinear n‖ ≤ (mellinLinearConstant + sampleConstant) * (n:ℝ)^1 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [rankLinear,Pi.sub_apply,add_mul]
  refine (norm_sub_le _ _).trans (add_le_add (rankDelta_bound n hn) ?_)
  rw [pow_one]
  exact (rankRound_bound n).trans (le_mul_of_one_le_right sampleConstant_nonneg hn')

theorem rankRound_analytic {s : ℂ} (hs : 1 < s.re) :
    AnalyticAt ℂ (LSeries rankRound) s := by
  have hb : LSeries.abscissaOfAbsConv rankRound ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_le_const ⟨sampleConstant, fun n _ => rankRound_bound n⟩
  exact LSeries_analyticOnNhd _ s (hb.trans_lt (by exact_mod_cast hs))

def rankCorrection (s : ℂ) : ℂ :=
  abelError rankLinear s + s * (abelError (fun n => (U n : ℂ)) (s+1) -
    LSeries rankRound (s+1))

theorem rankCorrection_analytic {s : ℂ} (hs : 0 < s.re) :
    AnalyticAt ℂ rankCorrection s := by
  have hl := (abel_properties rankLinear_zero
    (add_nonneg mellinLinearConstant_nonneg sampleConstant_nonneg) rankLinear_bound hs
    (by push_cast; linarith)).2
  have hs' : 1 < (s+1).re := by rw [Complex.add_re,Complex.one_re]; linarith
  have hu := (abel_properties (b := fun n => (U n : ℂ)) rankU_zero
    mellinLinearConstant_nonneg rankU_bound (zero_lt_one.trans hs')
    (by push_cast; linarith)).2
  have hshift : AnalyticAt ℂ (fun w : ℂ => w+1) s := by fun_prop
  have hid : AnalyticAt ℂ (fun w : ℂ => w) s := by fun_prop
  exact hl.add (hid.mul ((hu.sub (rankRound_analytic hs')).comp
    (f := fun w : ℂ => w+1) (x := s) hshift))

theorem rankJ_eq {s : ℂ} (hs : 1 < s.re) :
    rankJ s = LSeries primeMain s - rankCorrection s := by
  have hs' : 2 < (s+1).re := by rw [Complex.add_re,Complex.one_re]; linarith
  have hp := zero_lt_one.trans hs
  have hp' : 1 < (s+1).re := by linarith
  have hC := add_nonneg mellinLinearConstant_nonneg sampleConstant_nonneg
  have hd : LSeriesSummable rankDelta (s+1) :=
    poly_summable rankDelta_bound (by push_cast; linarith)
  have he : LSeriesSummable rankRound (s+1) :=
    LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => rankRound_bound n) hp'
  have hu : LSeriesSummable (fun n => (U n : ℂ)) (s+1+1) := by
    rw [show s+1+1 = s+2 by ring]
    exact rankM_summable hs
  have h1 := abel_difference (s := s) rankLinear_step rankLinear_zero
    (primeMain_summable hs) (show LSeriesSummable rankLinear (s+1) from hd.sub he)
    (abel_properties rankLinear_zero hC rankLinear_bound hp (by push_cast; linarith)).1
    (abel_boundary (s := s) hC rankLinear_bound (by push_cast; linarith))
  have h2 := abel_difference (s := s+1) (a := rankDelta) (b := fun n => (U n : ℂ)) (fun _ _ => rfl)
    rankU_zero hd hu
    (abel_properties (b := fun n => (U n : ℂ)) rankU_zero mellinLinearConstant_nonneg
      rankU_bound (zero_lt_one.trans hp') (by push_cast; linarith)).1
    (abel_boundary (s := s+1) (b := fun n => (U n : ℂ)) mellinLinearConstant_nonneg rankU_bound
      (by push_cast; linarith))
  have hlin : LSeries rankLinear (s+1) =
      LSeries rankDelta (s+1) - LSeries rankRound (s+1) := LSeries_sub hd he
  rw [hlin, h2, show s+1+1 = s+2 by ring] at h1
  rw [h1]
  unfold rankJ rankM rankCorrection abelError
  ring

end AttackOnTPC.RHTPC
