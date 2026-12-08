import MasterPackage.ScalarGPDefect_uncompiled
import MasterPackage.GenuineHerglotzData

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.ScalarDefectHerglotz_uncompiled

open SectorIdentity
open GPTraceMomentRib
open FiveFormulations
open GenuineHerglotz
open ScalarGPDefect_uncompiled

/-! UNCOMPILED. A separate, explicitly nonlinear loss-based Herglotz
representation. It is analytic on the entire plane and nonnegative imaginary
on the upper half-plane. It is NOT the old linear interpolating BKQR series
or a completed-L Herglotz transform. The scalar loss retains the convergence
criterion, not the original signed moment values. -/

def defectHerglotzData (G : GPTraceMomentData) : GenuineHerglotzData where
  profile := fun s r z => (sectorDefect G s r : ℂ) * z
  targetProfile := fun _ _ => 0
  profile_analytic := by
    intro s r z _hz
    exact analyticAt_const.mul analyticAt_id
  profile_im_nonneg := by
    intro s r z hz
    change 0 < z.im at hz
    simpa [Complex.mul_im] using
      mul_nonneg (sectorDefect_nonneg G s r) hz.le
  target_analytic := by
    intro s z _hz
    exact analyticAt_const
  target_im_nonneg := by
    intro s z _hz
    simp

theorem defectHerglotz_at_I_im
    (G : GPTraceMomentData) (s : MasterSector) (r : ℕ) :
    ((defectHerglotzData G).profile s r Complex.I).im = sectorDefect G s r := by
  simp [defectHerglotzData, Complex.mul_im]

theorem LOSS_HERGLOTZ_IFF_GP
    (G : GPTraceMomentData) (s : MasterSector) :
    GenuineHerglotzAt (defectHerglotzData G) s ↔ GPTraceMomentAt G s := by
  rw [GP_SECTOR_IFF_SCALAR_ZERO]
  constructor
  · intro h
    have hi := h Complex.I
    have him := (Complex.continuous_im.tendsto (0 : ℂ)).comp hi
    simpa [Function.comp_def, defectHerglotzData, GenuineHerglotzData.toHerglotzData,
      Complex.mul_im] using him
  · intro h z
    have hc : Tendsto (fun r : ℕ => (sectorDefect G s r : ℂ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp h
    have hp := hc.mul (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => z) atTop (𝓝 z))
    simpa [defectHerglotzData, GenuineHerglotzData.toHerglotzData] using hp

theorem LOSS_HERGLOTZ_FORMULATION_IFF_GP
    (G : GPTraceMomentData) :
    GenuineHerglotzFormulation (defectHerglotzData G) ↔
      GPTraceMomentFormulation G := by
  constructor
  · intro h s
    exact (LOSS_HERGLOTZ_IFF_GP G s).mp (h s)
  · intro h s
    exact (LOSS_HERGLOTZ_IFF_GP G s).mpr (h s)

end MasterPackage.ScalarDefectHerglotz_uncompiled
