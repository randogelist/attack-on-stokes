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

The equation is written in radians around the target phase -pi/2.
No nearest-integer function is needed in the downstream WA07 conversion.
-/
structure FaceCoreResidualWitness (H : ℕ) (t : ℝ) where
  turn : FaceCoreIndexType H → ℤ
  error : FaceCoreIndexType H → ℝ
  phase_eq :
    ∀ i : FaceCoreIndexType H,
      (positiveFaceWeightedPacket H).frequency i.1 * t =
        (error i - Real.pi / 2) +
          (turn i : ℝ) * (2 * Real.pi)

/-- Weighted squared phase-residual energy. -/
noncomputable def FaceCoreResidualWitness.energy
    {H : ℕ} {t : ℝ} (W : FaceCoreResidualWitness H t) : ℝ :=
  ∑ i : FaceCoreIndexType H,
    (positiveFaceWeightedPacket H).weight i.1 * (W.error i) ^ 2

/-- Residual energy is nonnegative. -/
theorem FaceCoreResidualWitness.energy_nonneg
    {H : ℕ} {t : ℝ} (W : FaceCoreResidualWitness H t) :
    0 ≤ W.energy := by
  unfold FaceCoreResidualWitness.energy
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg
    ((positiveFaceWeightedPacket H).weight_nonneg i.1)
    (sq_nonneg _)

/--
The actual core positive-face defect is at most one half of the weighted
squared radian residual energy.
-/
theorem faceCorePositiveDefect_le_half_residualEnergy
    {H : ℕ} {t : ℝ} (W : FaceCoreResidualWitness H t) :
    faceCorePositiveDefect H t ≤ (1 / 2 : ℝ) * W.energy := by
  unfold faceCorePositiveDefect FaceCoreResidualWitness.energy
  let e := faceCoreIndexEquivZero H
  have hsum :
      (∑ i : Fin (positiveFaceWeightedPacket H).n,
        if faceCoreIndex H i then
          (positiveFaceWeightedPacket H).weight i *
            (1 + Real.sin
              ((positiveFaceWeightedPacket H).frequency i * t))
        else 0)
      ≤
      ∑ i : FaceCoreIndexType H,
        (1 / 2 : ℝ) *
          ((positiveFaceWeightedPacket H).weight i.1 *
            (W.error i) ^ 2) := by
    rw [← Finset.sum_subtype (p := fun i =>
      faceCoreIndex H i)
      (f := fun i =>
        (positiveFaceWeightedPacket H).weight i *
          (1 + Real.sin
            ((positiveFaceWeightedPacket H).frequency i * t)))]
    apply Finset.sum_le_sum
    intro i _
    have hphase := W.phase_eq i
    have hsin :
        Real.sin
            ((positiveFaceWeightedPacket H).frequency i.1 * t) =
          Real.sin (W.error i - Real.pi / 2) := by
      rw [hphase]
      simpa using
        Real.sin_add_int_mul_two_pi
          (W.error i - Real.pi / 2) (W.turn i)
    have hscalar :
        1 + Real.sin
            ((positiveFaceWeightedPacket H).frequency i.1 * t)
          ≤ (W.error i) ^ 2 / 2 := by
      rw [hsin]
      exact one_add_sin_face_error_le
    have hw :
        0 ≤ (positiveFaceWeightedPacket H).weight i.1 :=
      (positiveFaceWeightedPacket H).weight_nonneg i.1
    calc
      (positiveFaceWeightedPacket H).weight i.1 *
          (1 + Real.sin
            ((positiveFaceWeightedPacket H).frequency i.1 * t))
        ≤
      (positiveFaceWeightedPacket H).weight i.1 *
          ((W.error i) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hscalar hw
      _ =
        (1 / 2 : ℝ) *
          ((positiveFaceWeightedPacket H).weight i.1 *
            (W.error i) ^ 2) := by ring
  calc
    faceCorePositiveDefect H t
      ≤ ∑ i : FaceCoreIndexType H,
          (1 / 2 : ℝ) *
            ((positiveFaceWeightedPacket H).weight i.1 *
              (W.error i) ^ 2) := hsum
    _ = (1 / 2 : ℝ) *
        ∑ i : FaceCoreIndexType H,
          (positiveFaceWeightedPacket H).weight i.1 *
            (W.error i) ^ 2 := by
      rw [Finset.mul_sum]

/--
Analytic Chen theorem-port in its natural squared-distance form.

The theorem port is now separated from the trigonometric WA07 observable.
All arithmetic compatibility and nonzero-form gap assumptions are identical
to the existing weighted-budget port.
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
