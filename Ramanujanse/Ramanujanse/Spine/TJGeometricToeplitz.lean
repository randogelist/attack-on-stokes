import RamanujansPackage.Spine.AX01_AHVRPNT_RS_Data
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-!
TJ02: actual finite geometric Toeplitz quadratic forms.
The holomorphic extension has the same real part as the Hermitian form.
Poisson's formula transfers the pointwise kernel estimates to that
form, including the boundary |w|=1 by direct polynomial evaluation.
No assumed matrix positivity or arithmetic/PDE transfer.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

open Set Metric MeasureTheory
open scoped BigOperators

namespace Ramanujanse
noncomputable section

def tjEnergy (m : ℕ) (a : ℕ → ℂ) : ℝ :=
  ∑ i ∈ Finset.range (m + 1), ‖a i‖ ^ 2

theorem TJ_ENERGY_NONNEG (m : ℕ) (a : ℕ → ℂ) : 0 ≤ tjEnergy m a :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

def tjEntry (w : ℂ) (i j : ℕ) : ℂ :=
  if i ≤ j then w ^ (j - i) else (starRingEnd ℂ) (w ^ (i - j))

def tjGeometricForm (w : ℂ) (m : ℕ) (a : ℕ → ℂ) : ℝ :=
  ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
    ((starRingEnd ℂ) (a i) * a j * tjEntry w i j).re

def tjHolForm (m : ℕ) (a : ℕ → ℂ) (w : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
    (if i ≤ j then (starRingEnd ℂ) (a i) * a j
      else (starRingEnd ℂ) ((starRingEnd ℂ) (a i) * a j)) *
        w ^ (if i ≤ j then j - i else i - j)

theorem TJ_HOL_FORM_RE (w : ℂ) (m : ℕ) (a : ℕ → ℂ) :
    (tjHolForm m a w).re = tjGeometricForm w m a := by
  unfold tjHolForm tjGeometricForm
  simp only [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hij : i ≤ j
  · simp only [tjEntry, if_pos hij]
  · simp only [tjEntry, if_neg hij]
    let c : ℂ := (starRingEnd ℂ) (a i) * a j
    change ((starRingEnd ℂ) c * w ^ (i-j)).re =
      (c * (starRingEnd ℂ) (w ^ (i-j))).re
    calc
      _ = ((starRingEnd ℂ) ((starRingEnd ℂ) c * w ^ (i-j))).re :=
        (Complex.conj_re _).symm
      _ = _ := by
        simp

theorem TJ_HOL_DIFFERENTIABLE (m : ℕ) (a : ℕ → ℂ) :
    Differentiable ℂ (tjHolForm m a) := by
  unfold tjHolForm
  apply Differentiable.fun_sum
  intro i hi
  apply Differentiable.fun_sum
  intro j hj
  by_cases hij : i ≤ j
  · simp only [if_pos hij]
    fun_prop
  · simp only [if_neg hij]
    fun_prop

theorem TJ_GEOMETRIC_CONTINUOUS (m : ℕ) (a : ℕ → ℂ) :
    Continuous (fun w : ℂ => tjGeometricForm w m a) := by
  have h : (fun w : ℂ => tjGeometricForm w m a) =
      fun w => (tjHolForm m a w).re := by
    funext w
    exact (TJ_HOL_FORM_RE w m a).symm
  rw [h]
  exact Complex.continuous_re.comp (TJ_HOL_DIFFERENTIABLE m a).continuous

theorem TJ_ENTRY_ZERO (i j : ℕ) :
    tjEntry 0 i j = if i = j then 1 else 0 := by
  by_cases he : i = j
  · subst j
    simp [tjEntry]
  · by_cases h : i ≤ j
    · have hpos : j - i ≠ 0 := by omega
      simp [tjEntry, he, h, zero_pow hpos]
    · have hpos : i - j ≠ 0 := by omega
      simp [tjEntry, he, h, zero_pow hpos]

theorem TJ_GEOMETRIC_ZERO (m : ℕ) (a : ℕ → ℂ) :
    tjGeometricForm 0 m a = tjEnergy m a := by
  unfold tjGeometricForm tjEnergy
  apply Finset.sum_congr rfl
  intro i hi
  calc
    _ = ((starRingEnd ℂ) (a i) * a i * tjEntry 0 i i).re := by
      apply Finset.sum_eq_single_of_mem i hi
      intro j hj hji
      have hij : i ≠ j := Ne.symm hji
      simp [TJ_ENTRY_ZERO, hij]
    _ = _ := by
      have hdiag : tjEntry (0 : ℂ) i i = 1 := by
        simp [tjEntry]
      rw [hdiag, mul_one, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem TJ_UNIT_ENTRY (w : ℂ) (hw : ‖w‖ = 1) (i j : ℕ) :
    tjEntry w i j = (starRingEnd ℂ) (w ^ i) * w ^ j := by
  have hu : (starRingEnd ℂ) w * w = 1 := by
    rw [Complex.conj_mul', hw] <;> norm_num
  have hp (k : ℕ) : (starRingEnd ℂ) (w ^ k) * w ^ k = 1 := by
    rw [map_pow, ← mul_pow, hu, one_pow]
  by_cases hij : i ≤ j
  · have hh : w ^ j = w ^ i * w ^ (j-i) := by
      have hidx : i + (j-i) = j := by omega
      rw [← pow_add, hidx]
    calc
      tjEntry w i j = w ^ (j-i) := by simp [tjEntry, hij]
      _ = ((starRingEnd ℂ) (w ^ i) * w ^ i) * w ^ (j-i) := by rw [hp, one_mul]
      _ = _ := by rw [mul_assoc, ← hh]
  · have hh : w ^ i = w ^ (i-j) * w ^ j := by
      have hidx : (i-j) + j = i := by omega
      rw [← pow_add, hidx]
    calc
      tjEntry w i j = (starRingEnd ℂ) (w ^ (i-j)) := by simp [tjEntry, hij]
      _ = (starRingEnd ℂ) (w ^ (i-j)) * ((starRingEnd ℂ) (w ^ j) * w ^ j) := by
        rw [hp, mul_one]
      _ = _ := by rw [← mul_assoc, ← map_mul, ← hh]

theorem TJ_UNIT_FORM (w : ℂ) (hw : ‖w‖ = 1) (m : ℕ) (a : ℕ → ℂ) :
    tjGeometricForm w m a = ‖∑ j ∈ Finset.range (m+1), a j * w ^ j‖ ^ 2 := by
  let P : ℂ := ∑ j ∈ Finset.range (m+1), a j * w ^ j
  have hpair (i j : ℕ) :
      (starRingEnd ℂ) (a i) * a j * tjEntry w i j =
        (starRingEnd ℂ) (a i * w ^ i) * (a j * w ^ j) := by
    rw [TJ_UNIT_ENTRY w hw i j, map_mul]
    ring
  calc
    tjGeometricForm w m a =
      (∑ i ∈ Finset.range (m+1), ∑ j ∈ Finset.range (m+1),
        (starRingEnd ℂ) (a i * w ^ i) * (a j * w ^ j)).re := by
          unfold tjGeometricForm
          simp only [hpair, Complex.re_sum]
    _ = ((starRingEnd ℂ) P * P).re := by
      apply congrArg Complex.re
      dsimp only [P]
      rw [map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
    _ = _ := by
      simp only [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, P]

theorem TJ_GEOMETRIC_CIRCLE_AVERAGE (m : ℕ) (a : ℕ → ℂ) :
    Real.circleAverage (fun z => tjGeometricForm z m a) 0 1 = tjEnergy m a := by
  have hd := TJ_HOL_DIFFERENTIABLE m a
  have hI : CircleIntegrable (tjHolForm m a) 0 1 :=
    hd.continuous.continuousOn.circleIntegrable'
  have hdc : DiffContOnCl ℂ (tjHolForm m a) (Metric.ball 0 |(1 : ℝ)|) :=
    hd.diffContOnCl
  have hmean : Real.circleAverage (tjHolForm m a) 0 1 = tjHolForm m a 0 :=
    hdc.circleAverage
  calc
    _ = Real.circleAverage (Complex.reCLM ∘ tjHolForm m a) 0 1 := by
      have hfun : (fun z : ℂ => tjGeometricForm z m a) =
          Complex.reCLM ∘ tjHolForm m a := by
        funext z
        change tjGeometricForm z m a = (tjHolForm m a z).re
        exact (TJ_HOL_FORM_RE z m a).symm
      rw [hfun]
    _ = _ := by
      rw [Complex.reCLM.circleAverage_comp_comm hI, hmean]
      change (tjHolForm m a 0).re = _
      rw [TJ_HOL_FORM_RE, TJ_GEOMETRIC_ZERO]

theorem TJ_POISSON_CONTINUOUS_ON_CIRCLE (w : ℂ) (hw : ‖w‖ < 1) :
    ContinuousOn (poissonKernel 0 w) (Metric.sphere 0 |(1 : ℝ)|) := by
  have hb : w ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
  rw [poissonKernel_eq_re_herglotzRieszKernel]
  exact Complex.continuous_re.comp_continuousOn (continuousOn_herglotzRieszKernel_sphere hb)

theorem TJ_GEOMETRIC_POISSON (w : ℂ) (hw : ‖w‖ < 1) (m : ℕ) (a : ℕ → ℂ) :
    Real.circleAverage (fun z => poissonKernel 0 w z * tjGeometricForm z m a) 0 1 =
      tjGeometricForm w m a := by
  have hb : w ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
  have hd := TJ_HOL_DIFFERENTIABLE m a
  have hI : CircleIntegrable (poissonKernel 0 w • tjHolForm m a) 0 1 :=
    ((TJ_POISSON_CONTINUOUS_ON_CIRCLE w hw).smul hd.continuous.continuousOn).circleIntegrable'
  have hdc : DiffContOnCl ℂ (tjHolForm m a) (Metric.ball 0 1) :=
    hd.diffContOnCl
  have hm := hdc.circleAverage_poissonKernel_smul hb
  calc
    _ = Real.circleAverage (Complex.reCLM ∘ (poissonKernel 0 w • tjHolForm m a)) 0 1 := by
      have hfun : (fun z : ℂ => poissonKernel 0 w z * tjGeometricForm z m a) =
          Complex.reCLM ∘ (poissonKernel 0 w • tjHolForm m a) := by
        funext z
        change poissonKernel 0 w z * tjGeometricForm z m a =
          ((poissonKernel 0 w z) • tjHolForm m a z).re
        rw [← TJ_HOL_FORM_RE z m a]
        simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
      rw [hfun]
    _ = _ := by
      rw [Complex.reCLM.circleAverage_comp_comm hI, hm]
      exact TJ_HOL_FORM_RE w m a

theorem TJ_GEOMETRIC_CIRCLE_SCALED (c : ℝ) (m : ℕ) (a : ℕ → ℂ) :
    Real.circleAverage (fun z => c * tjGeometricForm z m a) 0 1 =
      c * tjEnergy m a := by
  change Real.circleAverage (fun z => c • tjGeometricForm z m a) 0 1 = _
  rw [Real.circleAverage_fun_smul, TJ_GEOMETRIC_CIRCLE_AVERAGE, smul_eq_mul]

/-- Sharp one-pair lower and upper estimates from the actual Poisson kernel. -/
theorem TJ_GEOMETRIC_INTERIOR_BOUNDS (w : ℂ) (hw : ‖w‖ < 1)
    (m : ℕ) (a : ℕ → ℂ) :
    (1 - ‖w‖) / (1 + ‖w‖) * tjEnergy m a ≤ tjGeometricForm w m a ∧
      tjGeometricForm w m a ≤ (1 + ‖w‖) / (1 - ‖w‖) * tjEnergy m a := by
  have hb : w ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
  let f : ℂ → ℝ := fun z => tjGeometricForm z m a
  let l : ℝ := (1 - ‖w‖) / (1 + ‖w‖)
  let r : ℝ := (1 + ‖w‖) / (1 - ‖w‖)
  have hc : Continuous f := TJ_GEOMETRIC_CONTINUOUS m a
  have hi : CircleIntegrable (fun z => poissonKernel 0 w z * f z) 0 1 :=
    ((TJ_POISSON_CONTINUOUS_ON_CIRCLE w hw).mul hc.continuousOn).circleIntegrable'
  have hl : CircleIntegrable (fun z => l * f z) 0 1 :=
    (continuous_const.mul hc).continuousOn.circleIntegrable'
  have hr : CircleIntegrable (fun z => r * f z) 0 1 :=
    (continuous_const.mul hc).continuousOn.circleIntegrable'
  have hnon (z : ℂ) (hz : z ∈ Metric.sphere (0 : ℂ) |(1:ℝ)|) : 0 ≤ f z := by
    have hz' : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    change 0 ≤ tjGeometricForm z m a
    rw [TJ_UNIT_FORM z hz']
    positivity
  have hlow : Real.circleAverage (fun z => l * f z) 0 1 ≤
      Real.circleAverage (fun z => poissonKernel 0 w z * f z) 0 1 := by
    apply Real.circleAverage_mono hl hi
    intro z hz
    have hz' : z ∈ Metric.sphere (0 : ℂ) 1 := by simpa using hz
    have h := le_re_herglotzRieszKernel hz' hb
    have h' : l ≤ poissonKernel 0 w z := by
      rw [poissonKernel_eq_re_herglotzRieszKernel]
      simpa [l, Function.comp_apply, herglotzRieszKernel_def, sub_zero] using h
    exact mul_le_mul_of_nonneg_right h' (hnon z hz)
  have hupp : Real.circleAverage (fun z => poissonKernel 0 w z * f z) 0 1 ≤
      Real.circleAverage (fun z => r * f z) 0 1 := by
    apply Real.circleAverage_mono hi hr
    intro z hz
    have hz' : z ∈ Metric.sphere (0 : ℂ) 1 := by simpa using hz
    have h := re_herglotzRieszKernel_le hz' hb
    have h' : poissonKernel 0 w z ≤ r := by
      rw [poissonKernel_eq_re_herglotzRieszKernel]
      simpa [r, Function.comp_apply, herglotzRieszKernel_def, sub_zero] using h
    exact mul_le_mul_of_nonneg_right h' (hnon z hz)
  change Real.circleAverage (fun z => l * tjGeometricForm z m a) 0 1 ≤
    Real.circleAverage (fun z => poissonKernel 0 w z * tjGeometricForm z m a) 0 1 at hlow
  change Real.circleAverage (fun z => poissonKernel 0 w z * tjGeometricForm z m a) 0 1 ≤
    Real.circleAverage (fun z => r * tjGeometricForm z m a) 0 1 at hupp
  rw [TJ_GEOMETRIC_CIRCLE_SCALED, TJ_GEOMETRIC_POISSON w hw] at hlow
  rw [TJ_GEOMETRIC_CIRCLE_SCALED, TJ_GEOMETRIC_POISSON w hw] at hupp
  exact ⟨hlow, hupp⟩

theorem TJ_GEOMETRIC_CLOSED_DISK_LOWER (w : ℂ) (hw : ‖w‖ ≤ 1)
    (m : ℕ) (a : ℕ → ℂ) :
    (1 - ‖w‖) / (1 + ‖w‖) * tjEnergy m a ≤ tjGeometricForm w m a := by
  rcases lt_or_eq_of_le hw with h | h
  · exact (TJ_GEOMETRIC_INTERIOR_BOUNDS w h m a).1
  · rw [h, sub_self, zero_div, zero_mul, TJ_UNIT_FORM w h] <;> positivity

end
end Ramanujanse
