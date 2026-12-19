import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHGamma
import PreLean.Spine.Admission.PAHVRSampling
import AHVRPrimeMoments

/-!
# The principal prime-moment reconstruction at odd anchors

Order zero in the shifted AHVR tests gives the same compact functions
as the odd-anchor tests. The prime limit is taken at fixed support.
The subsequent support limit counts the principal ordinates with multiplicity.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH

open Filter LanglandsAssembly LanglandsAssembly.PLSIAxiomatic
open AHVR.PrimeReconstruction
open scoped Topology

theorem ahvrKernel_eq_oddWeight (k r : ℕ) (t : ℝ) :
    ahvrKernel 0 (ahvrArgument (ahvrSampleShift r) (k, 0)) t =
      criticalResolventWeight (oddAnchor (k + r)) t := by
  have hw : ahvrArgument (ahvrSampleShift r) (k, 0) - 1 / 2 = oddAnchor (k + r) := by
    simp only [ahvrArgument, ahvrSampleShift, oddAnchor, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat]
    ring
  rw [ahvrKernel_zero, hw, criticalResolventWeight, add_comm (t ^ 2)]

/-- Even translation by 2r of the k-th order-zero test gives anchor k+r. -/
theorem ahvrZeroTest_eq_oddTest (k r N : ℕ) :
    ahvrZeroTest (ahvrSampleShift r) (ahvrSampleShift_nonneg r) N (k, 0) =
      oddTest (k + r) N := by
  apply CompactlySupportedContinuousMap.ext
  intro t
  change taper N t * ahvrKernel 0 (ahvrArgument (ahvrSampleShift r) (k, 0)) t =
    taper N t * criticalResolventWeight (oddAnchor (k + r)) t
  rw [ahvrKernel_eq_oddWeight]

/-- The principal specialization supplies reconstruction and positivity
on all compactly supported continuous real tests. -/
def principalMomentPNT : LanglandsAssembly.PrincipalAHVRPNT where
  primeStatistic X f := weightedStatistic (fun t =>
    (primeMomentResponse (1 : DirichletCharacter ℂ 1) (width X) t).re) f
  zeroStatistic := AHVR.PrimeReconstruction.zeroStatistic (1 : DirichletCharacter ℂ 1)
  reconstruction := AHVR.principal_zeroCountingMeasure_from_primePowerMoments
  positiveZeroStatistic := by
    intro f hf
    unfold AHVR.PrimeReconstruction.zeroStatistic
    exact tsum_nonneg fun t => mul_nonneg (Nat.cast_nonneg _) (hf t)

theorem principal_limit (j N : ℕ) :
    Tendsto (fun X => principalMomentPNT.primeStatistic X (oddTest j N)) atTop
      (𝓝 (principalMomentPNT.zeroStatistic (oddTest j N))) :=
  principalMomentPNT.reconstruction (oddTest j N)

theorem principal_ordinates (j N : ℕ) :
    principalMomentPNT.zeroStatistic (oddTest j N) =
      ∑' i, oddTest j N (AHVR.xiOrdinate i) :=
  (spectrumStatistic_eq_zeroStatistic AHVR.principal_character_ahvr (oddTest j N)).symm

/-- The second limit concerns the support radius only. -/
theorem principal_window_limit (j : ℕ) :
    Tendsto (fun N => principalMomentPNT.zeroStatistic (oddTest j N)) atTop
      (𝓝 (∑' i, criticalResolventWeight (oddAnchor j) (AHVR.xiOrdinate i))) := by
  let x := ahvrArgument (ahvrSampleShift 0) (j, 0)
  have hx : 3 / 2 < x := ahvrArgument_gt (ahvrSampleShift_nonneg 0) (j, 0)
  have hk (t : ℝ) : criticalResolventWeight (oddAnchor j) t = ahvrKernel 0 x t :=
    (ahvrKernel_eq_oddWeight j 0 t).symm
  have hw (N : ℕ) : oddTest j N =
      ahvrWindow (ahvrKernel 0 x) (ahvrKernel_continuous 0 hx) N :=
    (ahvrZeroTest_eq_oddTest j 0 N).symm
  simp_rw [hw, hk]
  exact ahvrWindow_limit (ahvrKernel 0 x) (ahvrKernel_continuous 0 hx)
    (ahvrKernel_summable AHVR.principal_character_ahvr 0 hx).norm

#print axioms ahvrKernel_eq_oddWeight
#print axioms ahvrZeroTest_eq_oddTest
#print axioms principalMomentPNT
#print axioms principal_limit
#print axioms principal_ordinates
#print axioms principal_window_limit

end Secondgen.Admission.OddURH

end
