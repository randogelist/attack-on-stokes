import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.PhaseDefects_uncompiled
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
All coordinates of a weighted phase packet lie in a delta-neighborhood of the
positive Montgomery face -pi/2 modulo 2*pi.
-/
def WeightedPhasePacket.PositiveFaceBoxHit
    (P : WeightedPhasePacket) (t δ : ℝ) : Prop :=
  ∀ i : Fin P.n,
    ∃ m : ℤ, ∃ e : ℝ,
      |e| ≤ δ ∧
      P.frequency i * t =
        (e - Real.pi / 2) + (m : ℝ) * (2 * Real.pi)

/-- Scalar quadratic defect bound at the target face. -/
theorem one_add_sin_face_error_le
    {e : ℝ} :
    1 + Real.sin (e - Real.pi / 2) ≤ e ^ 2 / 2 := by
  rw [Real.sin_sub_pi_div_two]
  have hcos := Real.one_sub_sq_div_two_le_cos e
  linarith

/--
A uniform phase-box hit gives a quadratic weighted positive-face defect.
-/
theorem WeightedPhasePacket.positiveDefect_le_of_faceBoxHit
    (P : WeightedPhasePacket) {t δ : ℝ}
    (hδ : 0 ≤ δ)
    (hHit : P.PositiveFaceBoxHit t δ) :
    P.positiveDefect t ≤
      (δ ^ 2 / 2) * P.mass := by
  unfold WeightedPhasePacket.positiveDefect WeightedPhasePacket.mass
  calc
    ∑ i : Fin P.n,
        P.weight i * (1 + Real.sin (P.frequency i * t))
      ≤
      ∑ i : Fin P.n,
        P.weight i * (δ ^ 2 / 2) := by
          apply Finset.sum_le_sum
          intro i _
          obtain ⟨m, e, he, hphase⟩ := hHit i
          have hsin :
              Real.sin (P.frequency i * t) =
                Real.sin (e - Real.pi / 2) := by
            rw [hphase]
            simpa using
              Real.sin_add_int_mul_two_pi
                (e - Real.pi / 2) m
          have he_sq : e ^ 2 ≤ δ ^ 2 := by
            have he' : |e| ≤ |δ| := by
              simpa [abs_of_nonneg hδ] using he
            simpa [sq_abs] using
              (pow_le_pow_left₀ (abs_nonneg e) he' 2)
          have hscalar :
              1 + Real.sin (P.frequency i * t) ≤ δ ^ 2 / 2 := by
            rw [hsin]
            exact (one_add_sin_face_error_le (e := e)).trans
              (by linarith)
          exact mul_le_mul_of_nonneg_left hscalar (P.weight_nonneg i)
    _ = (δ ^ 2 / 2) * ∑ i : Fin P.n, P.weight i := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
