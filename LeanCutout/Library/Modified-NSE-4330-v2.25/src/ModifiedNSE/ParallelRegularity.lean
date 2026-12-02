import ModifiedNSE.ParallelCoverage
import MethbokeAddon.WeakFouriermanB.LocalGalerkinLimit
import MethbokeAddon.WeakFouriermanB.FiniteCapAdmission
import SingularClosure.HighOrderAccumulation

/-! Physical global solutions for smooth data with vanishing parallel-mode transport. -/

set_option autoImplicit false

namespace ModifiedNSE.ParallelCoverage
noncomputable section

open Set MeasureTheory SingularClosure QuasiFeffermanB MethbokeAddon.WeakFouriermanB
open scoped ENNReal Interval

/-- Every smooth-data Sobolev bound holds uniformly over the actual Galerkin
cutoffs of a parallel datum for all forward times. -/
theorem galerkin_sobolev_sq_le (ν : ℝ) (hν : 0 < ν)
    (a : Field) (ha : SmoothSigmaZero a) (hp : ParallelData a)
    (m N : ℕ) (g : GalerkinSolution ν a N) (t : ℝ) (ht : 0 ≤ t) :
    ‖g.sobolevState m t‖ ^ 2 ≤ ‖smoothDatumSobolev m a ha.smooth ha.periodic‖ ^ 2 := by
  let v := canonicalGalerkinSolution ν hν a ha N
  have hsame : v.coeff t = g.coeff t := canonicalGalerkinSolution_unique ν hν a ha N g ht
  calc
    ‖g.sobolevState m t‖ ^ 2 = highOrderEnergy m N (g.coeff t) :=
      (highOrderEnergy_eq_sobolev_norm_sq m N (g.coeff t)).symm
    _ = highOrderEnergy m N (v.coeff t) := congrArg (highOrderEnergy m N) hsame.symm
    _ ≤ highOrderEnergy m N (v.coeff 0) := by
      unfold highOrderEnergy
      apply Finset.sum_le_sum
      intro k _
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (canonical_normSq_le ν hν a ha hp N t ht k i)
        (pow_nonneg (torusSobolevWeight_pos k).le _)
    _ ≤ _ := v.highOrderEnergy_initial_le ha m

/-- Uniform H² control constructs a classical solution past the datum's QFB
cutoff. The initial velocity and normalized pressure use the native PDE contract. -/
theorem regular3_of_parallel (ν : ℝ) (hν : 0 < ν) (a : Field) (ha : SmoothSigmaZero a)
    (hp : ParallelData a) : Native.Regular3 ν a := by
  let H := cutoff (criticalL2Representative a) ν
  let T := H + 1
  let B := ‖smoothDatumSobolev 2 a ha.smooth ha.periodic‖ ^ 2
  have hH : 0 ≤ H := CUTOFF_NONNEG (criticalL2Representative a) hν
  have hHT : H < T := lt_add_one H
  have hT : 0 < T := hH.trans_lt hHT
  have hB : 0 ≤ B := sq_nonneg _
  have hbound (N : ℕ) (_hN : 1 ≤ N) (g : GalerkinSolution ν a N) :
      (∫ t in (0 : ℝ)..T, ‖g.sobolevState 2 t‖ ^ 2) ≤ T * B := by
    have hc : ContinuousOn (fun t => ‖g.sobolevState 2 t‖ ^ 2) (Icc (0 : ℝ) T) :=
      ((g.sobolevState_continuousOn 2).norm.pow 2).mono (fun _ ht => ht.1)
    calc
      _ ≤ ∫ _t in (0 : ℝ)..T, B :=
        intervalIntegral.integral_mono_on hT.le (hc.intervalIntegrable_of_Icc hT.le)
          intervalIntegrable_const (fun t ht => galerkin_sobolev_sq_le ν hν a ha hp 2 N g t ht.1)
      _ = _ := by simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  obtain ⟨L, hL⟩ := local_sobolev_flow_of_uniform_H2 ν hν a ha T hT (T * B)
    (mul_nonneg hT.le hB) hbound
  obtain ⟨U, P, hglobal, _⟩ := finite_cap_classical_admission ν T a L.velocity L.pressure
    hν hHT (L.initialClassicalFront hT a ha hL)
  exact ⟨U, P, hglobal⟩

theorem mem_physicalClass_of_parallel (ν : ℝ) (hν : 0 < ν) (a : Field)
    (ha : SmoothSigmaZero a) (hp : ParallelData a) : a ∈ NativeCoverage.physicalClass ν :=
  ⟨ha, (NativeAssembly.regular3_iff_torusFourierFinite ν hν a ha).mp
    (regular3_of_parallel ν hν a ha hp)⟩

end
end ModifiedNSE.ParallelCoverage
