import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreEntropy_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ClassicalZeroCountPort_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

theorem faceHeight_pos (H : ℕ) :
    0 < faceHeight H := by
  unfold faceHeight
  positivity

theorem faceLogScale_ge_one (H : ℕ) :
    1 ≤ faceLogScale H := by
  unfold faceLogScale
  linarith [abs_nonneg (Real.log (faceHeight H))]

theorem faceCoreHeight_pos (H : ℕ) :
    0 < faceCoreHeight H := by
  unfold faceCoreHeight
  exact div_pos (faceHeight_pos H)
    (pow_pos (zero_lt_one.trans_le (faceLogScale_ge_one H)) _)

theorem faceCoreHeight_le_faceHeight (H : ℕ) :
    faceCoreHeight H ≤ faceHeight H := by
  unfold faceCoreHeight
  have hL : 1 ≤ (faceLogScale H) ^ 3 :=
    one_le_pow₀ (faceLogScale_ge_one H)
  exact (div_le_iff₀ (pow_pos
    (zero_lt_one.trans_le (faceLogScale_ge_one H)) 3)).2
    (by
      have hT := (faceHeight_pos H).le
      nlinarith)

/-- Filtered face coordinates in the thin Bessel core. -/
def FaceCoreIndexType (H : ℕ) : Type :=
  {i : Fin (positiveFaceWeightedPacket H).n // faceCoreIndex H i}

noncomputable instance faceCoreIndexType_fintype (H : ℕ) :
    Fintype (FaceCoreIndexType H) :=
  Fintype.ofFinite _

/--
The thin-core coordinate subtype is exactly the distinct critical-line zero
carrier up to U_T.
-/
noncomputable def faceCoreIndexEquivZero (H : ℕ) :
    FaceCoreIndexType H ≃
      ZetaCriticalZeroUpToHeight (faceCoreHeight H) where
  toFun i := by
    let sT := positiveFaceIndexEquivZero H i.1
    exact ⟨sT.1, by
      refine ⟨sT.property.1, sT.property.2.1, sT.property.2.2.1, ?_⟩
      simpa [faceCoreIndex, positiveFace_frequency_eq_zero_im] using i.2⟩
  invFun s := by
    let sT : ZetaCriticalZeroUpToHeight (faceHeight H) :=
      ⟨s.1, by
        refine ⟨s.property.1, s.property.2.1, s.property.2.2.1, ?_⟩
        exact s.property.2.2.2.trans (faceCoreHeight_le_faceHeight H)⟩
    let i := (positiveFaceIndexEquivZero H).symm sT
    refine ⟨i, ?_⟩
    unfold faceCoreIndex
    simpa [i, sT] using s.property.2.2.2
  left_inv i := by
    apply Subtype.ext
    apply (positiveFaceIndexEquivZero H).injective
    rfl
  right_inv s := by
    apply Subtype.ext
    rfl

/-- Core-card definition is the cardinality of its subtype. -/
theorem faceCoreCard_eq_fintypeCard (H : ℕ) :
    faceCoreCard H = Fintype.card (FaceCoreIndexType H) := by
  unfold faceCoreCard FaceCoreIndexType
  simpa using Fintype.card_subtype_iff.mpr (by rfl)

/-- The retained core coordinate count is exactly the distinct-zero coordinate count at U_H. -/
theorem faceCoreCard_eq_criticalZeroCoordinateCount (H : ℕ) :
    faceCoreCard H =
      criticalZeroCoordinateCount (faceCoreHeight H) := by
  rw [faceCoreCard_eq_fintypeCard]
  rw [Fintype.card_congr (faceCoreIndexEquivZero H)]
  rfl

/-- Distinct core coordinates are bounded by the multiplicity-weighted count. -/
theorem faceCoreCard_le_criticalZeroCount (H : ℕ) :
    faceCoreCard H ≤ criticalZeroCount (faceCoreHeight H) := by
  rw [faceCoreCard_eq_fintypeCard]
  rw [Fintype.card_congr (faceCoreIndexEquivZero H)]
  unfold criticalZeroCount
  calc
    Fintype.card (ZetaCriticalZeroUpToHeight (faceCoreHeight H))
      = ∑ _s : ZetaCriticalZeroUpToHeight (faceCoreHeight H), 1 := by simp
    _ ≤ ∑ s : ZetaCriticalZeroUpToHeight (faceCoreHeight H),
        analyticOrderNatAt riemannZeta s.1 := by
          apply Finset.sum_le_sum
          intro s _
          exact zetaCriticalZero_multiplicity_pos s
    _ = _ := rfl

/--
The Fejer core weight is at most the un-tapered reciprocal-zero weight.
-/
theorem faceCore_weight_le_reciprocal
    (H : ℕ) (i : FaceCoreIndexType H) :
    (positiveFaceWeightedPacket H).weight i.1 ≤
      2 * (analyticOrderNatAt riemannZeta
        (faceCoreIndexEquivZero H i).1 : ℝ) /
        (faceCoreIndexEquivZero H i).1.im := by
  rw [positiveFace_weight_eq_zero_formula]
  have hγpos :
      0 < (faceCoreIndexEquivZero H i).1.im :=
    (faceCoreIndexEquivZero H i).property.2.2.1
  have hγT :
      (faceCoreIndexEquivZero H i).1.im ≤ faceHeight H :=
    (faceCoreIndexEquivZero H i).property.2.2.2.trans
      (faceCoreHeight_le_faceHeight H)
  have htaper :
      0 ≤ 1 - (faceCoreIndexEquivZero H i).1.im / faceHeight H := by
    exact sub_nonneg.mpr ((div_le_one (faceHeight_pos H)).2 hγT)
  have htaper1 :
      1 - (faceCoreIndexEquivZero H i).1.im / faceHeight H ≤ 1 := by
    have := div_nonneg hγpos.le (faceHeight_pos H).le
    linarith
  have hm :
      0 ≤ (analyticOrderNatAt riemannZeta
        (faceCoreIndexEquivZero H i).1 : ℝ) := by positivity
  apply div_le_div_of_nonneg_right _ hγpos.le
  nlinarith

/--
The total core mass is bounded by the critical reciprocal mass at U_T.
-/
def FaceCoreMassUpperBridge : Prop :=
  ∀ H : ℕ,
    faceCoreMass H ≤ criticalReciprocalMass (faceCoreHeight H)

/--
The lower bridge retains the Fejer taper exactly: core mass loses at most
2 N(U_T)/T from the un-tapered reciprocal mass.
-/
def FaceCoreMassLowerBridge : Prop :=
  ∀ H : ℕ,
    criticalReciprocalMass (faceCoreHeight H) -
        2 * (criticalZeroCount (faceCoreHeight H) : ℝ) / faceHeight H
      ≤ faceCoreMass H

/--
Finite reindexing bundle. Both statements are finite-sum consequences of
`faceCoreIndexEquivZero`; they are theoremic targets, not research inputs.
-/
def FaceCoreFiniteMassBridge : Prop :=
  FaceCoreMassUpperBridge ∧ FaceCoreMassLowerBridge

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
