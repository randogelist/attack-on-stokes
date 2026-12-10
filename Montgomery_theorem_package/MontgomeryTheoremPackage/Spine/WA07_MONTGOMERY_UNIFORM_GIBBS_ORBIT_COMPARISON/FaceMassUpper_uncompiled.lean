import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreMassIdentity_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ClassicalZeroCountPort_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Eventual quadratic logarithmic upper bound for the full Fejer face mass. -/
def PositiveFaceMassUpper : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∃ N : ℕ, ∀ H : ℕ, N ≤ H →
      (positiveFaceWeightedPacket H).mass ≤
        C * (faceLogScale H) ^ 2

/--
The classical reciprocal-zero mass asymptotic gives the face-mass upper bound.
The Fejer count correction has favorable sign.
-/
theorem criticalZeroSupport_to_positiveFaceMassUpper
    (Z : CriticalZeroCountSupport) :
    PositiveFaceMassUpper := by
  refine ⟨(1 / (2 * Real.pi)) + Z.Cmass + 1, ?_, Z.threshold, ?_⟩
  · have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  · intro H hH
    let T := faceHeight H
    have hZT : (Z.threshold : ℝ) ≤ T := by
      dsimp [T, faceHeight]
      exact_mod_cast (hH.trans (Nat.le_add_right H 2))
    have herr := Z.reciprocal_mass_error T hZT
    have hcount :
        0 ≤ 2 * (criticalZeroCount T : ℝ) / T := by
      have hT : 0 < T := by
        dsimp [T, faceHeight]
        positivity
      positivity
    have hmass :
        (positiveFaceWeightedPacket H).mass ≤
          criticalReciprocalMass T := by
      rw [positiveFaceMass_exact]
      dsimp [T]
      linarith
    have hrec :
        criticalReciprocalMass T ≤
          (Real.log T) ^ 2 / (2 * Real.pi) +
            Z.Cmass * (1 + |Real.log T|) := by
      have hup := (abs_le.mp herr).2
      linarith
    have hL : faceLogScale H = 1 + |Real.log T| := by
      rfl
    have hlogsq :
        (Real.log T) ^ 2 ≤ (1 + |Real.log T|) ^ 2 := by
      have ha : |Real.log T| ≤ 1 + |Real.log T| := by linarith [abs_nonneg (Real.log T)]
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    have hlin :
        1 + |Real.log T| ≤ (1 + |Real.log T|) ^ 2 := by
      have h1 : 1 ≤ 1 + |Real.log T| := by linarith [abs_nonneg (Real.log T)]
      nlinarith
    rw [hL]
    calc
      (positiveFaceWeightedPacket H).mass
        ≤ criticalReciprocalMass T := hmass
      _ ≤ (Real.log T) ^ 2 / (2 * Real.pi) +
          Z.Cmass * (1 + |Real.log T|) := hrec
      _ ≤ ((1 / (2 * Real.pi)) + Z.Cmass + 1) *
          (1 + |Real.log T|) ^ 2 := by
            have hz : 0 ≤ Z.Cmass := Z.Cmass_nonneg
            have hp : 0 ≤ 1 / (2 * Real.pi) := by positivity
            have h1 := mul_le_mul_of_nonneg_left hlogsq hp
            have h2 := mul_le_mul_of_nonneg_left hlin hz
            nlinarith

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
