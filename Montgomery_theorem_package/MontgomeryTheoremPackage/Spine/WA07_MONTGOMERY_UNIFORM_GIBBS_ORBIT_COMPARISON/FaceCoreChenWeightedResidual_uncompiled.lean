import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreWeightedBudgetReceiver_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCorePhaseGeometry_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Concrete phase residuals on the retained face core.

Residual coordinates are carried on the original finite packet index.  The
phase equation is required only on indices belonging to the thin core.
-/
structure FaceCoreResidualWitness (H : ℕ) (t : ℝ) where
  turn : Fin (positiveFaceWeightedPacket H).n → ℤ
  error : Fin (positiveFaceWeightedPacket H).n → ℝ
  phase_eq :
    ∀ i : Fin (positiveFaceWeightedPacket H).n,
      faceCoreIndex H i →
      (positiveFaceWeightedPacket H).frequency i * t =
        (error i - Real.pi / 2) +
          (turn i : ℝ) * (2 * Real.pi)

/-- Weighted squared phase-residual energy, restricted to the thin core. -/
noncomputable def FaceCoreResidualWitness.energy
    {H : ℕ} {t : ℝ} (W : FaceCoreResidualWitness H t) : ℝ :=
  ∑ i : Fin (positiveFaceWeightedPacket H).n,
    if faceCoreIndex H i then
      (positiveFaceWeightedPacket H).weight i * (W.error i) ^ 2
    else 0

/-- Residual energy is nonnegative. -/
theorem FaceCoreResidualWitness.energy_nonneg
    {H : ℕ} {t : ℝ} (W : FaceCoreResidualWitness H t) :
    0 ≤ W.energy := by
  unfold FaceCoreResidualWitness.energy
  apply Finset.sum_nonneg
  intro i _
  by_cases hi : faceCoreIndex H i
  · simp [hi, (positiveFaceWeightedPacket H).weight_nonneg i]
  · simp [hi]

/--
The actual core positive-face defect is at most one half of the weighted
squared radian residual energy.
-/
theorem faceCorePositiveDefect_le_half_residualEnergy
    {H : ℕ} {t : ℝ} (W : FaceCoreResidualWitness H t) :
    faceCorePositiveDefect H t ≤ (1 / 2 : ℝ) * W.energy := by
  unfold faceCorePositiveDefect FaceCoreResidualWitness.energy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : faceCoreIndex H i
  · simp only [hi, if_true]
    have hphase := W.phase_eq i hi
    have hsin :
        Real.sin ((positiveFaceWeightedPacket H).frequency i * t) =
          Real.sin (W.error i - Real.pi / 2) := by
      rw [hphase]
      simpa using
        Real.sin_add_int_mul_two_pi
          (W.error i - Real.pi / 2) (W.turn i)
    have hscalar :
        1 + Real.sin ((positiveFaceWeightedPacket H).frequency i * t)
          ≤ (W.error i) ^ 2 / 2 := by
      rw [hsin]
      exact one_add_sin_face_error_le
    have hw :
        0 ≤ (positiveFaceWeightedPacket H).weight i :=
      (positiveFaceWeightedPacket H).weight_nonneg i
    calc
      (positiveFaceWeightedPacket H).weight i *
          (1 + Real.sin
            ((positiveFaceWeightedPacket H).frequency i * t))
        ≤
      (positiveFaceWeightedPacket H).weight i *
          ((W.error i) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hscalar hw
      _ =
        (1 / 2 : ℝ) *
          ((positiveFaceWeightedPacket H).weight i *
            (W.error i) ^ 2) := by ring
  · simp [hi]

/--
Analytic Chen theorem-port in its natural squared-distance form.

The theorem port is separated from the trigonometric WA07 observable.  All
arithmetic compatibility and nonzero-form gap assumptions are identical to the
existing weighted-budget port.
-/
def QuantitativeChenFaceCoreWeightedResidualPort : Prop :=
  ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ H : ℕ,
      ∀ B : FaceCoreBudget H, B.Admissible →
        ∀ gap start L : ℝ,
          0 < gap →
          0 < L →
          (∀ k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ,
            FaceCoreModeWithinWeightedBudget B k →
            FaceCoreQuarterCompatible k) →
          (∀ k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ,
            FaceCoreModeWithinWeightedBudget B k →
            faceCoreLinearForm H k ≠ 0 →
            gap ≤ |faceCoreLinearForm H k|) →
          ∃ t : ℝ, ∃ W : FaceCoreResidualWitness H t,
            start ≤ t ∧ t ≤ start + L ∧
            W.energy ≤
              2 * C₁ * faceWeightedBudgetApproximationCost B +
              2 * C₂ * faceCoreMass H *
                faceWeightedBudgetEntropyFactor B / (L * gap)

/--
The natural residual theorem-port theoremically supplies the existing direct
WA07 weighted-defect port.
-/
theorem weightedResidualPort_to_weightedDefectPort
    (h : QuantitativeChenFaceCoreWeightedResidualPort) :
    QuantitativeChenFaceCoreWeightedBudgetPort := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hPort⟩ := h
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  intro H B hB gap start L hgap hL hCompat hForms
  obtain ⟨t, W, hstart, hend, hEnergy⟩ :=
    hPort H B hB gap start L hgap hL hCompat hForms
  refine ⟨t, hstart, hend, ?_⟩
  have hDef := faceCorePositiveDefect_le_half_residualEnergy W
  calc
    faceCorePositiveDefect H t
      ≤ (1 / 2 : ℝ) * W.energy := hDef
    _ ≤
      (1 / 2 : ℝ) *
        (2 * C₁ * faceWeightedBudgetApproximationCost B +
          2 * C₂ * faceCoreMass H *
            faceWeightedBudgetEntropyFactor B / (L * gap)) :=
      mul_le_mul_of_nonneg_left hEnergy (by norm_num)
    _ =
      C₁ * faceWeightedBudgetApproximationCost B +
        C₂ * faceCoreMass H *
          faceWeightedBudgetEntropyFactor B / (L * gap) := by ring

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
