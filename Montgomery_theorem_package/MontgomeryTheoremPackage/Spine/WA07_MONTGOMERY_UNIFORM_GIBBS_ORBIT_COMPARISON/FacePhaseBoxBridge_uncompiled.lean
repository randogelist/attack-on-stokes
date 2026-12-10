import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualZetaPackets_uncompiled
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
All coordinates of a weighted phase packet lie within delta of the ordinary
positive-face target -pi/2 modulo 2*pi.
-/
def WeightedPhasePacket.PositiveFaceBoxHit
    (P : WeightedPhasePacket) (t δ : ℝ) : Prop :=
  ∀ i : Fin P.n, ∃ m : ℤ,
    |P.frequency i * t + Real.pi / 2 - (m : ℝ) * (2 * Real.pi)| ≤ δ

/--
Exact trigonometric identity converting distance from the -pi/2 phase face
into the positive defect.
-/
theorem one_add_sin_eq_one_sub_cos_phaseError
    (x : ℝ) (m : ℤ) :
    1 + Real.sin x =
      1 - Real.cos (x + Real.pi / 2 - (m : ℝ) * (2 * Real.pi)) := by
  let e := x + Real.pi / 2 - (m : ℝ) * (2 * Real.pi)
  have heq :
      e + (m : ℝ) * (2 * Real.pi) = x + Real.pi / 2 := by
    dsimp [e]
    ring
  have hcos :
      Real.cos e = Real.cos (x + Real.pi / 2) := by
    rw [← heq, Real.cos_add_int_mul_two_pi]
  rw [Real.cos_add_pi_div_two] at hcos
  linarith

/--
Quadratic defect control at one coordinate.
-/
theorem one_add_sin_le_half_sq_of_phaseError
    {x δ : ℝ} (hδ : 0 ≤ δ) (m : ℤ)
    (hphase :
      |x + Real.pi / 2 - (m : ℝ) * (2 * Real.pi)| ≤ δ) :
    1 + Real.sin x ≤ δ ^ 2 / 2 := by
  let e := x + Real.pi / 2 - (m : ℝ) * (2 * Real.pi)
  have hcos := Real.one_sub_sq_div_two_le_cos e
  have habs : |e| ≤ δ := by
    simpa [e] using hphase
  have hsq : e ^ 2 ≤ δ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg e) habs 2
  rw [one_add_sin_eq_one_sub_cos_phaseError x m]
  linarith

/--
A uniform phase-box hit gives the exact weighted Fejer defect bound used by
the WA07 positive-face receiver.
-/
theorem WeightedPhasePacket.positiveDefect_le_of_positiveFaceBoxHit
    (P : WeightedPhasePacket) {t δ : ℝ}
    (hδ : 0 ≤ δ)
    (hHit : P.PositiveFaceBoxHit t δ) :
    P.positiveDefect t ≤ (δ ^ 2 / 2) * P.mass := by
  unfold WeightedPhasePacket.positiveDefect WeightedPhasePacket.mass
  calc
    ∑ i : Fin P.n,
        P.weight i * (1 + Real.sin (P.frequency i * t))
      ≤
      ∑ i : Fin P.n,
        P.weight i * (δ ^ 2 / 2) := by
          apply Finset.sum_le_sum
          intro i _
          obtain ⟨m, hm⟩ := hHit i
          exact mul_le_mul_of_nonneg_left
            (one_add_sin_le_half_sq_of_phaseError hδ m hm)
            (P.weight_nonneg i)
    _ = (δ ^ 2 / 2) * ∑ i : Fin P.n, P.weight i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

/--
Canonical positive-face specialization.
-/
theorem positiveFace_defect_le_of_boxHit
    (H : ℕ) {t δ : ℝ}
    (hδ : 0 ≤ δ)
    (hHit : (positiveFaceWeightedPacket H).PositiveFaceBoxHit t δ) :
    (positiveFaceWeightedPacket H).positiveDefect t ≤
      (δ ^ 2 / 2) * (positiveFaceWeightedPacket H).mass :=
  WeightedPhasePacket.positiveDefect_le_of_positiveFaceBoxHit
    (positiveFaceWeightedPacket H) hδ hHit

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
