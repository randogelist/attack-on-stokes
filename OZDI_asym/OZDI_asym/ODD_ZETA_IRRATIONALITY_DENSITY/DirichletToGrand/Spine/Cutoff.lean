import LanglandsAssembly.GrandRHLaguerreGenerating
import LanglandsAssembly.GrandRHTaylorEquivalence
import Mathlib.Analysis.Complex.Liouville

/-! The cutoff 6^k needs only the absolute moment already in the continuation
input. A bounded error suffices both for exponential growth and after division
by k+1. The registered cutoff is unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Secondgen.Admission.OddURH.DirichletToGrand

open Filter Metric LanglandsAssembly
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHPrimeTail
open LanglandsAssembly.GrandRHEulerTaylorExchange LanglandsAssembly.GrandRHLaguerreGenerating

def shortLaguerre (A : AutomorphicData) (d : A.Datum) (k : ℕ) : ℂ :=
  poleTaylorCoefficient A d k -
    5 * (∑ n ∈ Finset.Icc 2 (6 ^ k), primeLaguerreTerm A d k n)

private theorem kernel_bound (x : ℝ) (hx : 0 ≤ x) (w : ℂ) (hw : ‖w‖ = 1 / 6) :
    ‖laguerreKernel x w‖ ≤ (36 / 25 : ℝ) * Real.exp (x * (3 / 20)) := by
  have hd : (5 / 6 : ℝ) ≤ ‖1 - w‖ := by
    have h := norm_sub_norm_le (1 : ℂ) w
    rw [norm_one, hw] at h
    linarith
  have hp : 0 < Complex.normSq (1 - w) := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith
  have hs : Complex.normSq w = 1 / 36 := by
    rw [Complex.normSq_eq_norm_sq, hw]
    norm_num
  have he : Complex.normSq (1 - w) = 1 - 2 * w.re + Complex.normSq w := by
    simp [Complex.normSq_apply] <;> ring
  have hr : -(3 / 20 : ℝ) ≤ (w / (1 - w)).re := by
    have eq : (w / (1 - w)).re = (w.re - Complex.normSq w) / Complex.normSq (1 - w) := by
      rw [Complex.div_re, ← add_div, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, Complex.normSq_apply w]
      ring
    rw [eq]
    apply (le_div_iff₀ hp).mpr
    linarith [(abs_le.mp (Complex.abs_re_le_norm w)).1]
  have harg : (-(x : ℂ) * w / (1 - w)).re ≤ x * (3 / 20) := by
    rw [mul_div_assoc, neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith [mul_le_mul_of_nonneg_left hr hx]
  unfold laguerreKernel
  rw [norm_div, norm_pow, Complex.norm_exp]
  calc
    _ ≤ Real.exp (x * (3 / 20)) / (5 / 6 : ℝ) ^ 2 :=
      div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr harg)
        (by norm_num) (by nlinarith)
    _ = _ := by ring

/-- Apply the proved generating series on the circle of radius 1/6. -/
theorem laguerre_six (k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    |laguerreOne k x| ≤ (36 / 25 : ℝ) * Real.exp (x * (3 / 20)) * 6 ^ k := by
  let G := laguerreKernel x
  let c : ℕ → ℂ := fun j => (laguerreOne j x : ℂ)
  have hp : HasFPowerSeriesAt G (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
    rw [hasFPowerSeriesAt_iff']
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 5)]
      with w hw
    have hn : ‖w‖ < 1 / 5 := by simpa only [Metric.mem_ball, dist_zero_right] using hw
    simpa only [G, c, sub_zero, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm]
      using scalarLaguerreExpansion_native x hx w hn
  have ha : AnalyticOnNhd ℂ G (ball 0 1) := by
    intro w hw
    have hne : 1 - w ≠ 0 := by
      intro h
      have hw' : ‖w‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hw
      rw [← sub_eq_zero.mp h, norm_one] at hw'
      exact (lt_irrefl _ hw')
    have hden : AnalyticAt ℂ (fun z : ℂ => 1 - z) w := analyticAt_const.sub analyticAt_id
    have hnum : AnalyticAt ℂ (fun z : ℂ => -(x : ℂ) * z / (1 - z)) w :=
      (analyticAt_const.mul analyticAt_id).div hden hne
    exact hnum.cexp'.div (hden.pow 2) (pow_ne_zero _ hne)
  have ht : HasFPowerSeriesAt G (FormalMultilinearSeries.ofScalars ℂ
      (fun j => iteratedDeriv j G 0 / (Nat.factorial j : ℂ))) 0 :=
    (ha 0 (Metric.mem_ball_self (by norm_num))).hasFPowerSeriesAt
  have hk := congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ => q.coeff k)
    (hp.eq_formalMultilinearSeries ht)
  simp only [FormalMultilinearSeries.coeff_ofScalars, c] at hk
  let C := (36 / 25 : ℝ) * Real.exp (x * (3 / 20))
  have hd : DiffContOnCl ℂ G (ball 0 (1 / 6 : ℝ)) :=
    ha.differentiableOn.diffContOnCl_ball (closedBall_subset_ball (by norm_num))
  have hs : ∀ w ∈ sphere (0 : ℂ) (1 / 6 : ℝ), ‖G w‖ ≤ C := by
    intro w hw
    exact kernel_bound x hx w (by simpa only [Metric.mem_sphere, dist_zero_right] using hw)
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    k (by norm_num : (0 : ℝ) < 1 / 6) hd hs
  have hf : 0 < (Nat.factorial k : ℝ) := by positivity
  calc
    |laguerreOne k x| = ‖(laguerreOne k x : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖iteratedDeriv k G 0‖ / (Nat.factorial k : ℝ) := by
      rw [hk, norm_div, Complex.norm_natCast]
    _ ≤ C / (1 / 6 : ℝ) ^ k := by
      apply (div_le_iff₀ hf).mpr
      calc
        _ ≤ (Nat.factorial k : ℝ) * C / (1 / 6 : ℝ) ^ k := h
        _ = _ := by ring
    _ = _ := by rw [div_pow, one_pow, div_div_eq_mul_div, div_one]

private theorem six_term (A : AutomorphicData) (d : A.Datum) (k n : ℕ)
    (hout : n ∉ Finset.Icc 2 (6 ^ k)) :
    ‖fullPrimeTerm A d k n‖ ≤ (36 / 25 : ℝ) * absolutePrimeWeight A d n := by
  by_cases hn : 2 ≤ n
  · have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlog : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have h6 : (6 : ℝ) ^ k ≤ n := by
      have hlt : (6 : ℕ) ^ k < n := lt_of_not_ge fun h => hout (Finset.mem_Icc.mpr ⟨hn, h⟩)
      exact_mod_cast hlt.le
    have hL := laguerre_six k (5 * Real.log (n : ℝ)) (by positivity)
    have he : Real.exp (5 * Real.log (n : ℝ) * (3 / 20)) =
        (n : ℝ) ^ (3 / 4 : ℝ) := by
      rw [Real.rpow_def_of_pos hn0]
      congr 1
      ring
    rw [he] at hL
    have hprod : (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (5 / 4 : ℝ) =
        (n : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_add hn0, show (3/4:ℝ) + 5/4 = 2 by norm_num]
      exact Real.rpow_natCast (n : ℝ) 2
    rw [fullPrimeTerm, if_pos hn, absolutePrimeWeight, if_pos hn]
    unfold primeLaguerreTerm
    rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
    change _ ≤ (36 / 25 : ℝ) * (‖A.vonMangoldt d n‖ / (n : ℝ) ^ (5 / 4 : ℝ))
    calc
      _ ≤ ‖A.vonMangoldt d n‖ / (n : ℝ) ^ (3 : ℕ) *
          ((36 / 25 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (hL.trans (mul_le_mul_of_nonneg_left h6 (by positivity))) (by positivity)
      _ = _ := by
        have hq : (n : ℝ) ^ (3 / 4 : ℝ) * n / (n : ℝ) ^ (3 : ℕ) =
            1 / (n : ℝ) ^ (5 / 4 : ℝ) := by
          apply (div_eq_div_iff₀ (by positivity) (by positivity)).mpr
          rw [mul_right_comm _ (n : ℝ), hprod]
          ring
        calc
          _ = (36 / 25 : ℝ) * ‖A.vonMangoldt d n‖ *
              ((n : ℝ) ^ (3 / 4 : ℝ) * n / (n : ℝ) ^ (3 : ℕ)) := by ring
          _ = _ := by rw [hq]; ring
  · simp [fullPrimeTerm, absolutePrimeWeight, hn]

theorem bounded_six (A : AutomorphicData)
    (I : PrimeLaguerreIdentity A) (P : AbsolutePrimeMomentSummability A) (D : A.Datum) :
    BoundedDifference (taylorCoefficient A D) (shortLaguerre A D) := by
  let w := absolutePrimeWeight A D
  have hw : Summable w := P D
  have hn : ∀ n, 0 ≤ w n := absolutePrimeWeight_nonneg A D
  refine ⟨5 * ((36 / 25 : ℝ) * ∑' n : ℕ, w n),
    mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (tsum_nonneg hn)), ?_⟩
  intro k
  let S : Finset ℕ := Finset.Icc 2 (6 ^ k)
  have hf : HasSum (fullPrimeTerm A D k)
      ((poleTaylorCoefficient A D k - taylorCoefficient A D k) / 5) := by
    unfold fullPrimeTerm
    exact I D k
  have htail :
      ‖(poleTaylorCoefficient A D k - taylorCoefficient A D k) / 5 -
        ∑ n ∈ S, fullPrimeTerm A D k n‖ ≤
        (36 / 25 : ℝ) * ∑' n : ℕ, w n :=
    norm_sub_finsetSum_le_majorant _ _ S w _
      hf hw hn (by norm_num) (six_term A D k)
  have hhead : (∑ n ∈ S, fullPrimeTerm A D k n) =
      ∑ n ∈ Finset.Icc 2 (6 ^ k), primeLaguerreTerm A D k n := by
    apply Finset.sum_congr rfl
    intro n h
    have h2 : 2 ≤ n := (Finset.mem_Icc.mp (show n ∈ Finset.Icc 2 (6 ^ k) from h)).1
    simp [fullPrimeTerm, h2]
  have hid :
      taylorCoefficient A D k - shortLaguerre A D k =
        (-5 : ℂ) * ((poleTaylorCoefficient A D k - taylorCoefficient A D k) / 5 -
          ∑ n ∈ S, fullPrimeTerm A D k n) := by
    rw [hhead]
    unfold shortLaguerre
    ring
  rw [hid, norm_mul]
  have h5 : ‖(-5 : ℂ)‖ = 5 := by simp
  rw [h5]
  exact mul_le_mul_of_nonneg_left htail (by norm_num)

end Secondgen.Admission.OddURH.DirichletToGrand

end
