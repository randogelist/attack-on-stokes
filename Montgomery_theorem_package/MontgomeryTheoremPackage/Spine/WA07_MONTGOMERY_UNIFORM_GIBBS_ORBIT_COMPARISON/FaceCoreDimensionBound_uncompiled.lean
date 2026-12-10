import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreAsymptoticsPort_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreClassicalBridge_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreEntropy_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
FaceCoreAsymptotics alone eventually bounds the exact distinct core dimension
by T * L, where T=faceHeight and L=faceLogScale.

This uses only:
  coordinate count = faceCoreCard
  faceCoreCard <= faceCoreEntropy
  entropy <= faceTilt * L^2
  faceTilt = T/L.
-/
theorem faceCoreCoordinateCount_le_height_mul_logScale
    (hAsym : FaceCoreAsymptotics) :
    ∃ N : ℕ, ∀ H : ℕ, N ≤ H →
      (criticalZeroCoordinateCount (faceCoreHeight H) : ℝ) ≤
        faceHeight H * faceLogScale H := by
  obtain ⟨N, hN⟩ := hAsym.2 1 zero_lt_one
  refine ⟨N, ?_⟩
  intro H hH
  have hent := hN H hH
  have hcard :
      (criticalZeroCoordinateCount (faceCoreHeight H) : ℝ) ≤
        faceCoreEntropy H := by
    rw [← faceCoreCard_eq_criticalZeroCoordinateCount]
    exact faceCoreCard_le_entropy H
  have hL : 0 < faceLogScale H := faceLogScale_pos H
  have htilt :
      faceTilt H * (faceLogScale H) ^ 2 =
        faceHeight H * faceLogScale H := by
    unfold faceTilt
    field_simp [hL.ne']
    ring
  calc
    (criticalZeroCoordinateCount (faceCoreHeight H) : ℝ)
      ≤ faceCoreEntropy H := hcard
    _ ≤ 1 * faceTilt H * (faceLogScale H) ^ 2 := hent
    _ = faceHeight H * faceLogScale H := by
      rw [one_mul, htilt]

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
