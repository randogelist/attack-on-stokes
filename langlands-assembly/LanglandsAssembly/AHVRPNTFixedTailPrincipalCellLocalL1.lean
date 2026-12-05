import LanglandsAssembly.AHVRPNTFixedTailPrincipalCellTail
import LanglandsAssembly.AHVRPNTFixedTailBoundaryL1

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LanglandsAssembly
namespace AHVRPNTFixedTailPrincipalCellLocalL1

open AHVRPNTSharpCutoff
open AHVRPNTFixedTailBoundaryL1
open AHVRPNTFixedTailPrincipalCellIdentity
open AHVRPNTFixedTailPrincipalCellBound
open AHVRPNTFixedTailPrincipalCellTail

open Finset

/-!
# Compact-height L1 bound for the principal-cell correction

The scalar principal-cell tail is uniform in the height variable. This module
lifts that bound to the exact localL1 norm on [-T,T].

Each individual cell error is first shown continuous in height by dominated
convergence using the already proved real-kernel bound. Finite sums are
therefore integrable on compact height intervals. Integrating the uniform
pointwise tail bound costs only the interval length 2T.
-/

/-- Continuity of one principal cell error in the height parameter. -/
theorem principalCellError_continuous
    (b : ℝ) (hb : 0 ≤ b)
    (N : ℕ) (hN : 1 ≤ N) :
    Continuous (fun t : ℝ => principalCellError b t N) := by
  have heq :
      (fun t : ℝ => principalCellError b t N) =
        fun t : ℝ =>
          ∫ u in (N : ℝ)..((N + 1 : ℕ) : ℝ),
            principalCellKernel b t N u := by
    funext t
    exact principalCellError_eq_integral_kernel b t N hN
  rw [heq]
  let K : ℝ := b * Real.rpow (N : ℝ) (-b - (3 / 2 : ℝ))
  have hK : 0 ≤ K := by
    exact mul_nonneg hb (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hNN : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by norm_num
  apply intervalIntegral.continuous_of_dominated_interval
    (μ := volume) (bound := fun _ : ℝ => K)
  · intro t
    rw [uIoc_of_le hNN]
    have hcont :
        ContinuousOn (principalCellKernel b t N)
          (Icc (N : ℝ) ((N + 1 : ℕ) : ℝ)) := by
      intro u hu
      have hN0 : (0 : ℝ) < (N : ℝ) := by
        exact_mod_cast (show 0 < N by omega)
      have hu0 : 0 < u := hN0.trans_le hu.1
      unfold principalCellKernel
      have hc :
          ContinuousAt
            (fun x : ℝ => (x : ℂ) ^ (-(criticalPoint t))) u :=
        Complex.continuousAt_ofReal_cpow_const u
          (-(criticalPoint t)) (Or.inr hu0.ne')
      have hr :
          ContinuousAt (fun x : ℝ => x ^ (-b)) u :=
        (Real.hasDerivAt_rpow_const
          (p := -b) (Or.inl hu0.ne')).continuousAt
      exact hc.continuousWithinAt.mul
        (Complex.continuous_ofReal.comp_continuousWithinAt
          (hr.continuousWithinAt.sub continuousWithinAt_const))
    exact
      (hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioc
  · intro t
    apply Filter.Eventually.of_forall
    intro u hu
    rw [uIoc_of_le hNN] at hu
    have hIcc :
        u ∈ Icc (N : ℝ) ((N + 1 : ℕ) : ℝ) :=
      ⟨hu.1.le, hu.2⟩
    have hN0 : (0 : ℝ) < (N : ℝ) := by
      exact_mod_cast (show 0 < N by omega)
    rw [norm_principalCellKernel b t N u
      (hN0.trans_lt hu.1)]
    exact real_principal_kernel_le b hb N hN u hIcc
  · exact intervalIntegrable_const
  · apply Filter.Eventually.of_forall
    intro u hu
    rw [uIoc_of_le hNN] at hu
    have hN0 : (0 : ℝ) < (N : ℝ) := by
      exact_mod_cast (show 0 < N by omega)
    have hu0 : 0 < u := hN0.trans_lt hu.1
    unfold principalCellKernel
    exact
      ((Complex.continuous_const_cpow (u : ℂ)).comp
        criticalPoint_continuous.neg).mul continuous_const

/-- Finite real principal-cell tail at height t. -/
def principalCellRealTail
    (b : ℝ) (X Y : ℕ) (t : ℝ) : ℝ :=
  ∑ N ∈ Ico X Y, (principalCellError b t N).re

theorem principalCellRealTail_continuous
    (b : ℝ) (hb : 0 ≤ b)
    (X Y : ℕ) (hX : 1 ≤ X) :
    Continuous (principalCellRealTail b X Y) := by
  unfold principalCellRealTail
  apply continuous_finsetSum
  intro N hN
  exact Complex.continuous_re.comp
    (principalCellError_continuous b hb N
      (by
        have hNX := (mem_Ico.mp hN).1
        exact hX.trans hNX.le))

/-- Uniform pointwise principal-tail bound. -/
theorem abs_principalCellRealTail_le
    (b0 b1 b : ℝ)
    (hb0 : 0 < b0) (hb01 : b0 ≤ b1)
    (hbL : b0 ≤ b) (hbR : b ≤ b1)
    (X Y : ℕ) (hX : 2 ≤ X) (hXY : X ≤ Y)
    (t : ℝ) :
    |principalCellRealTail b X Y t| ≤
      principalCellTailCoefficient b0 b1 *
        tailRate b0 X := by
  unfold principalCellRealTail
  calc
    |∑ N ∈ Ico X Y, (principalCellError b t N).re|
        ≤ ∑ N ∈ Ico X Y,
            |(principalCellError b t N).re| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ N ∈ Ico X Y,
          ‖principalCellError b t N‖ := by
      apply sum_le_sum
      intro N hN
      exact Complex.abs_re_le_norm _
    _ ≤ ∑ N ∈ Ico X Y,
          b * Real.rpow (N : ℝ) (-b - (3 / 2 : ℝ)) := by
      apply sum_le_sum
      intro N hN
      exact PRINCIPAL_CELL_ERROR_BOUND b
        (le_trans hb0.le hbL) t N
        (by
          have hNX := (mem_Ico.mp hN).1
          omega)
    _ ≤ principalCellTailCoefficient b0 b1 *
          tailRate b0 X :=
      PRINCIPAL_CELL_SCALAR_TAIL_LE_TAIL_RATE
        b0 b1 b hb0 hb01 hbL hbR X Y hX hXY

/-- Compact-height L1 principal-tail bound. -/
theorem PRINCIPAL_CELL_LOCAL_L1_TAIL_LE_TAIL_RATE
    (b0 b1 b T : ℝ)
    (hb0 : 0 < b0) (hb01 : b0 ≤ b1)
    (hbL : b0 ≤ b) (hbR : b ≤ b1)
    (hT : 0 < T)
    (X Y : ℕ) (hX : 2 ≤ X) (hXY : X ≤ Y) :
    localL1 (principalCellRealTail b X Y) T ≤
      (2 * T * principalCellTailCoefficient b0 b1) *
        tailRate b0 X := by
  let K : ℝ :=
    principalCellTailCoefficient b0 b1 * tailRate b0 X
  have hb : 0 ≤ b := le_trans hb0.le hbL
  have hcont :
      Continuous (principalCellRealTail b X Y) :=
    principalCellRealTail_continuous b hb X Y
      (by omega)
  have hfi :
      IntegrableOn
        (fun t : ℝ => |principalCellRealTail b X Y t|)
        (Icc (-T) T) :=
    hcont.abs.integrableOn_Icc
  have hgi :
      IntegrableOn (fun _ : ℝ => K) (Icc (-T) T) :=
    integrableOn_const
  have hmono :
      (∫ t in Icc (-T) T,
        |principalCellRealTail b X Y t|) ≤
      ∫ _t in Icc (-T) T, K := by
    exact setIntegral_mono_on hfi hgi measurableSet_Icc
      (fun t ht =>
        abs_principalCellRealTail_le
          b0 b1 b hb0 hb01 hbL hbR X Y hX hXY t)
  unfold localL1
  calc
    (∫ t in Icc (-T) T,
      |principalCellRealTail b X Y t|)
        ≤ ∫ _t in Icc (-T) T, K := hmono
    _ = (2 * T) * K := by
      simp only [MeasureTheory.setIntegral_const,
        MeasureTheory.measureReal_def, Real.volume_Icc]
      rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ T - (-T))]
      ring
    _ =
      (2 * T * principalCellTailCoefficient b0 b1) *
        tailRate b0 X := by
      unfold K
      ring

end AHVRPNTFixedTailPrincipalCellLocalL1
end LanglandsAssembly
