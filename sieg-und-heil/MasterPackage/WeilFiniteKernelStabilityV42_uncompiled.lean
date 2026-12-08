import MasterPackage.WeilNumericalEnclosureV41_uncompiled
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology Interval

namespace MasterPackage.WeilFiniteKernelStabilityV42

open LanglandsAssembly.AHVRPNTSharpCutoff
open AttackOnTPC.FixedAnchor
open AttackOnTPC.WeilKernel
open AttackOnTPC.UniversalShiftedEdge
open WeilCertifiedTailV40
open WeilUniformCertificateHeightV41

/-!
# V42: stable finite Weil zero evaluation

Native integral identity for sinc, unit-Lipschitz cosine and the
compact cutoff give a global Lipschitz bound for the actual test.
A complete finite zero list inside the compact support is still
an explicit input. No numerical zero completeness or multiplicity
determination is asserted. Uncompiled source candidate.
-/

theorem sinc_eq_cos_interval (x : ℝ) :
    Real.sinc x = ∫ s in (0 : ℝ)..1, Real.cos (x*s) := by
  by_cases hx : x=0
  · subst x
    simp
  · rw [Real.sinc_of_ne_zero hx, intervalIntegral.integral_comp_mul_left
      Real.cos hx, intervalIntegral.integral_cos]
    simp [smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- A global bound, including the removable zero of sinc. -/
theorem SINC_ABS_DIFFERENCE_LE (x y : ℝ) :
    |Real.sinc x-Real.sinc y| ≤ |x-y| := by
  have hx : IntervalIntegrable (fun s : ℝ => Real.cos (x*s))
      volume 0 1 := (by fun_prop : Continuous
        (fun s : ℝ => Real.cos (x*s))).intervalIntegrable _ _
  have hy : IntervalIntegrable (fun s : ℝ => Real.cos (y*s))
      volume 0 1 := (by fun_prop : Continuous
        (fun s : ℝ => Real.cos (y*s))).intervalIntegrable _ _
  rw [sinc_eq_cos_interval, sinc_eq_cos_interval,
    ← intervalIntegral.integral_sub hx hy]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (C := |x-y|)
    (f := fun s : ℝ => Real.cos (x*s)-Real.cos (y*s))
    (fun s hs => by
      have hs' : s ∈ Set.Ioc (0 : ℝ) 1 := by
        simpa [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hs
      rw [Real.norm_eq_abs]
      calc
        _ ≤ |x*s-y*s| := Real.abs_cos_sub_cos_le _ _
        _ = |x-y|*|s| := by rw [← sub_mul, abs_mul]
        _ ≤ |x-y|*1 := mul_le_mul_of_nonneg_left
          (by rw [abs_of_nonneg hs'.1.le]; exact hs'.2) (abs_nonneg _)
        _ = _ := mul_one _)
  simpa [Real.norm_eq_abs] using h

/-- Product error with bounded first and fourth factors. -/
theorem abs_product_difference_le (a b c d : ℝ) :
    |a*b-c*d| ≤ |a|*|b-d|+|a-c|*|d| := by
  rw [show a*b-c*d = a*(b-d)+(a-c)*d by ring]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul,abs_mul])

theorem sinc_square_abs_difference_le (x y : ℝ) :
    |Real.sinc x^2-Real.sinc y^2| ≤ 2*|x-y| := by
  have h := abs_product_difference_le
    (Real.sinc x) (Real.sinc x) (Real.sinc y) (Real.sinc y)
  have ha := Real.abs_sinc_le_one x
  have hb := Real.abs_sinc_le_one y
  have hc := SINC_ABS_DIFFERENCE_LE x y
  calc
    _ ≤ |Real.sinc x|*|Real.sinc x-Real.sinc y|+
        |Real.sinc x-Real.sinc y|*|Real.sinc y| := by
          simpa only [pow_two] using h
    _ ≤ 1*|x-y|+|x-y|*1 :=
      add_le_add (mul_le_mul ha hc (abs_nonneg _) zero_le_one)
        (mul_le_mul hc hb (abs_nonneg _) (abs_nonneg _))
    _ = _ := by ring

theorem abs_realTest_le_amplitude (n : ℕ) (hn : 2 ≤ n) (t : ℝ) :
    |realTest n t| ≤ isolationRadius n/Real.pi := by
  have hd := radius_pos hn
  have hs : |Real.sinc (isolationRadius n*t/2)|^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _)
      (Real.abs_sinc_le_one (isolationRadius n*t/2)) 2
  have hc := Real.abs_cos_le_one (frequency n*t)
  unfold realTest
  rw [abs_mul,abs_mul,abs_of_nonneg (div_nonneg hd.le Real.pi_pos.le),abs_pow]
  calc
    _ ≤ (isolationRadius n/Real.pi)*1*1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity)) hc
        (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- Lipschitz estimate for the untruncated real Weil test. -/
theorem REAL_TEST_ABS_DIFFERENCE_LE (n : ℕ) (hn : 2 ≤ n) (t u : ℝ) :
    |realTest n t-realTest n u| ≤
      (isolationRadius n/Real.pi)*(isolationRadius n+frequency n)*|t-u| := by
  let d := isolationRadius n
  let w := frequency n
  have hd : 0 < d := radius_pos hn
  have hw : 0 ≤ w := frequency_nonneg n
  let a := Real.sinc (d*t/2)^2
  let b := Real.cos (w*t)
  let c := Real.sinc (d*u/2)^2
  let e := Real.cos (w*u)
  have ha : |a| ≤ 1 := by
    dsimp [a]
    rw [abs_pow]
    simpa using pow_le_pow_left₀ (abs_nonneg _)
      (Real.abs_sinc_le_one (d*t/2)) 2
  have he : |e| ≤ 1 := Real.abs_cos_le_one _
  have hs : |a-c| ≤ d*|t-u| := by
    dsimp [a,c]
    calc
      _ ≤ 2*|d*t/2-d*u/2| := sinc_square_abs_difference_le _ _
      _ = _ := by
        rw [show d*t/2-d*u/2 = (d/2)*(t-u) by ring,
          abs_mul,abs_of_nonneg (by positivity : 0 ≤ d/2)]
        ring
  have hc : |b-e| ≤ w*|t-u| := by
    dsimp [b,e]
    calc
      _ ≤ |w*t-w*u| := Real.abs_cos_sub_cos_le _ _
      _ = _ := by rw [← mul_sub,abs_mul,abs_of_nonneg hw]
  have hprod : |a*b-c*e| ≤ (d+w)*|t-u| := by
    calc
      _ ≤ |a|*|b-e|+|a-c|*|e| := abs_product_difference_le _ _ _ _
      _ ≤ 1*(w*|t-u|)+(d*|t-u|)*1 :=
        add_le_add (mul_le_mul ha hc (abs_nonneg _) zero_le_one)
          (mul_le_mul hs he (abs_nonneg _) (by positivity))
      _ = _ := by ring
  change |d/Real.pi*a*b-d/Real.pi*c*e| ≤ _
  rw [show d/Real.pi*a*b-d/Real.pi*c*e =
    d/Real.pi*(a*b-c*e) by ring,abs_mul,
    abs_of_nonneg (div_nonneg hd.le Real.pi_pos.le)]
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left hprod (div_nonneg hd.le Real.pi_pos.le)

theorem abs_abs_difference_le (t u : ℝ) :
    ||t|-|u|| ≤ |t-u| := by
  have h1 := abs_add_le (t-u) u
  have h2 := abs_add_le (u-t) t
  rw [sub_add_cancel] at h1 h2
  rw [abs_sub_comm u t] at h2
  exact abs_le.2 ⟨by linarith,by linarith⟩

/-- The actual compact cutoff is globally unit-Lipschitz. -/
theorem CUTOFF_ABS_DIFFERENCE_LE (M : ℕ) (t u : ℝ) :
    |compactCutoff (M : ℝ) t-compactCutoff (M : ℝ) u| ≤ |t-u| := by
  change |max 0 (min 1 ((M : ℝ)+1-|t|))-
    max 0 (min 1 ((M : ℝ)+1-|u|))| ≤ _
  have hmax := abs_max_sub_max_le_max (0 : ℝ)
    (min 1 ((M : ℝ)+1-|t|)) 0 (min 1 ((M : ℝ)+1-|u|))
  have hmin := abs_min_sub_min_le_max (1 : ℝ)
    ((M : ℝ)+1-|t|) 1 ((M : ℝ)+1-|u|)
  simp only [sub_self,abs_zero,max_eq_right (abs_nonneg _)] at hmax hmin
  have he : (M : ℝ)+1-|t|-((M : ℝ)+1-|u|) = |u|-|t| := by ring
  rw [he,abs_sub_comm] at hmin
  exact hmax.trans (hmin.trans (abs_abs_difference_le t u))

def compactWeilKernel (M n : ℕ) (t : ℝ) : ℝ :=
  compactCutoff (M : ℝ) t*realTest n t

def kernelLipschitzBound (n : ℕ) : ℝ :=
  isolationRadius n/Real.pi*(1+isolationRadius n+frequency n)

theorem kernelLipschitzBound_nonneg (n : ℕ) (hn : 2 ≤ n) :
    0 ≤ kernelLipschitzBound n := by
  have hd := radius_pos hn
  have hw := frequency_nonneg n
  unfold kernelLipschitzBound
  positivity

theorem COMPACT_WEIL_KERNEL_ABS_DIFFERENCE_LE
    (M n : ℕ) (hn : 2 ≤ n) (t u : ℝ) :
    |compactWeilKernel M n t-compactWeilKernel M n u| ≤
      kernelLipschitzBound n*|t-u| := by
  have hd := radius_pos hn
  have hw := frequency_nonneg n
  have hc := cutoff_bounds M t
  unfold compactWeilKernel
  calc
    _ ≤ |compactCutoff (M : ℝ) t|*|realTest n t-realTest n u|+
      |compactCutoff (M : ℝ) t-compactCutoff (M : ℝ) u|*|realTest n u| :=
        abs_product_difference_le _ _ _ _
    _ ≤ 1*((isolationRadius n/Real.pi)*(isolationRadius n+frequency n)*|t-u|)+
        |t-u|*(isolationRadius n/Real.pi) := by
      apply add_le_add
      · exact mul_le_mul (by rwa [abs_of_nonneg hc.1])
          (REAL_TEST_ABS_DIFFERENCE_LE n hn t u) (abs_nonneg _) zero_le_one
      · exact mul_le_mul (CUTOFF_ABS_DIFFERENCE_LE M t u)
          (abs_realTest_le_amplitude n hn u) (abs_nonneg _) (abs_nonneg _)
    _ = _ := by unfold kernelLipschitzBound; ring

theorem compactWeilKernel_eq_zero_outside
    (M n : ℕ) (t : ℝ) (ht : (M : ℝ)+1 ≤ |t|) :
    compactWeilKernel M n t = 0 := by
  have hc : compactCutoff (M : ℝ) t=0 := by
    change max 0 (min 1 ((M : ℝ)+1-|t|)) = 0
    exact max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr ht))
  simp [compactWeilKernel,hc]

/-- Completeness refers to actual nonzero multiplicities in the support,
    not merely a list of approximate zeros that happened to be found. -/
def CompleteZeroWindow (M : ℕ) (S : Finset ℝ) : Prop :=
  ∀ t : ℝ, |t| < (M : ℝ)+1 → multiplicity principal t ≠ 0 → t ∈ S

/-- Once completeness is supplied, the actual zero statistic is a finite sum. -/
theorem ZERO_STATISTIC_EQ_COMPLETE_FINITE_SUM
    (M n : ℕ) (S : Finset ℝ) (hS : CompleteZeroWindow M S) :
    zeroStatistic principal (cutoffTest M n) =
      ∑ t ∈ S, (multiplicity principal t : ℝ)*compactWeilKernel M n t := by
  change (∑' t : ℝ, (multiplicity principal t : ℝ)*compactWeilKernel M n t) = _
  apply tsum_eq_sum
  intro t ht
  by_cases hz : multiplicity principal t=0
  · simp [hz]
  · have hout : (M : ℝ)+1 ≤ |t| := by
      by_contra h
      exact ht (hS t (lt_of_not_ge h) hz)
    rw [compactWeilKernel_eq_zero_outside M n t hout,mul_zero]

end MasterPackage.WeilFiniteKernelStabilityV42

#print axioms MasterPackage.WeilFiniteKernelStabilityV42.SINC_ABS_DIFFERENCE_LE
#print axioms MasterPackage.WeilFiniteKernelStabilityV42.REAL_TEST_ABS_DIFFERENCE_LE
#print axioms MasterPackage.WeilFiniteKernelStabilityV42.COMPACT_WEIL_KERNEL_ABS_DIFFERENCE_LE
#print axioms MasterPackage.WeilFiniteKernelStabilityV42.ZERO_STATISTIC_EQ_COMPLETE_FINITE_SUM
