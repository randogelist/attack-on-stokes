import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreClassicalBridge_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Face-core mass as a sum over the filtered coordinate subtype. -/
theorem faceCoreMass_eq_subtype_sum (H : ℕ) :
    faceCoreMass H =
      ∑ i : FaceCoreIndexType H,
        (positiveFaceWeightedPacket H).weight i.1 := by
  unfold faceCoreMass FaceCoreIndexType
  classical
  simpa [Finset.sum_subtype_eq_sum_filter]

/-- Reindex the face-core mass by the literal critical zero carrier up to U_H. -/
theorem faceCoreMass_eq_zero_sum (H : ℕ) :
    faceCoreMass H =
      ∑ s : ZetaCriticalZeroUpToHeight (faceCoreHeight H),
        2 * (analyticOrderNatAt riemannZeta s.1 : ℝ) *
          (1 - s.1.im / faceHeight H) / s.1.im := by
  rw [faceCoreMass_eq_subtype_sum]
  exact Fintype.sum_equiv
    (faceCoreIndexEquivZero H)
    (fun i : FaceCoreIndexType H =>
      (positiveFaceWeightedPacket H).weight i.1)
    (fun s : ZetaCriticalZeroUpToHeight (faceCoreHeight H) =>
      2 * (analyticOrderNatAt riemannZeta s.1 : ℝ) *
        (1 - s.1.im / faceHeight H) / s.1.im)
    (fun i => by
      rw [positiveFace_weight_eq_zero_formula])

/--
Exact core-mass identity:
Fejer taper subtracts precisely 2*N(U_H)/T_H from the un-tapered reciprocal
mass.
-/
theorem faceCoreMass_exact (H : ℕ) :
    faceCoreMass H =
      criticalReciprocalMass (faceCoreHeight H) -
        2 * (criticalZeroCount (faceCoreHeight H) : ℝ) / faceHeight H := by
  rw [faceCoreMass_eq_zero_sum]
  unfold criticalReciprocalMass criticalZeroCount
  rw [Nat.cast_sum]
  calc
    ∑ s : ZetaCriticalZeroUpToHeight (faceCoreHeight H),
        2 * (analyticOrderNatAt riemannZeta s.1 : ℝ) *
          (1 - s.1.im / faceHeight H) / s.1.im
      =
        ∑ s : ZetaCriticalZeroUpToHeight (faceCoreHeight H),
          (2 * (analyticOrderNatAt riemannZeta s.1 : ℝ) / s.1.im -
            2 * (analyticOrderNatAt riemannZeta s.1 : ℝ) / faceHeight H) := by
          apply Finset.sum_congr rfl
          intro s _
          have him : s.1.im ≠ 0 :=
            ne_of_gt s.property.2.2.1
          have hT : faceHeight H ≠ 0 :=
            ne_of_gt (faceHeight_pos H)
          field_simp [him, hT]
          ring
    _ =
        (2 * ∑ s : ZetaCriticalZeroUpToHeight (faceCoreHeight H),
          (analyticOrderNatAt riemannZeta s.1 : ℝ) / s.1.im) -
        2 * (∑ s : ZetaCriticalZeroUpToHeight (faceCoreHeight H),
          (analyticOrderNatAt riemannZeta s.1 : ℝ)) / faceHeight H := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1
          rw [← Finset.sum_div]
          apply Finset.sum_congr rfl
          intro s _
          ring
    _ = _ := by ring

/-- Reindex the full positive-face mass by the literal critical zero carrier. -/
theorem positiveFaceMass_eq_zero_sum (H : ℕ) :
    (positiveFaceWeightedPacket H).mass =
      ∑ s : ZetaCriticalZeroUpToHeight (faceHeight H),
        2 * (analyticOrderNatAt riemannZeta s.1 : ℝ) *
          (1 - s.1.im / faceHeight H) / s.1.im := by
  unfold WeightedPhasePacket.mass
  exact Fintype.sum_equiv
    (positiveFaceIndexEquivZero H)
    (fun i : Fin (positiveFaceWeightedPacket H).n =>
      (positiveFaceWeightedPacket H).weight i)
    (fun s : ZetaCriticalZeroUpToHeight (faceHeight H) =>
      2 * (analyticOrderNatAt riemannZeta s.1 : ℝ) *
        (1 - s.1.im / faceHeight H) / s.1.im)
    (fun i => by
      rw [positiveFace_weight_eq_zero_formula])

/-- Exact full Fejer mass identity. -/
theorem positiveFaceMass_exact (H : ℕ) :
    (positiveFaceWeightedPacket H).mass =
      criticalReciprocalMass (faceHeight H) -
        2 * (criticalZeroCount (faceHeight H) : ℝ) / faceHeight H := by
  rw [positiveFaceMass_eq_zero_sum]
  unfold criticalReciprocalMass criticalZeroCount
  rw [Nat.cast_sum]
  calc
    ∑ s : ZetaCriticalZeroUpToHeight (faceHeight H),
        2 * (analyticOrderNatAt riemannZeta s.1 : ℝ) *
          (1 - s.1.im / faceHeight H) / s.1.im
      =
        ∑ s : ZetaCriticalZeroUpToHeight (faceHeight H),
          (2 * (analyticOrderNatAt riemannZeta s.1 : ℝ) / s.1.im -
            2 * (analyticOrderNatAt riemannZeta s.1 : ℝ) / faceHeight H) := by
          apply Finset.sum_congr rfl
          intro s _
          have him : s.1.im ≠ 0 := ne_of_gt s.property.2.2.1
          have hT : faceHeight H ≠ 0 := ne_of_gt (faceHeight_pos H)
          field_simp [him, hT]
          ring
    _ =
        (2 * ∑ s : ZetaCriticalZeroUpToHeight (faceHeight H),
          (analyticOrderNatAt riemannZeta s.1 : ℝ) / s.1.im) -
        2 * (∑ s : ZetaCriticalZeroUpToHeight (faceHeight H),
          (analyticOrderNatAt riemannZeta s.1 : ℝ)) / faceHeight H := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1
          rw [← Finset.sum_div]
          apply Finset.sum_congr rfl
          intro s _
          ring
    _ = _ := by ring

/--
Exact difference between the full Fejer mass and the thin core mass.
The count correction has the favorable sign.
-/
theorem positiveFaceMass_sub_core_exact (H : ℕ) :
    (positiveFaceWeightedPacket H).mass - faceCoreMass H =
      (criticalReciprocalMass (faceHeight H) -
        criticalReciprocalMass (faceCoreHeight H)) -
      2 * ((criticalZeroCount (faceHeight H) : ℝ) -
        (criticalZeroCount (faceCoreHeight H) : ℝ)) / faceHeight H := by
  rw [positiveFaceMass_exact, faceCoreMass_exact]
  ring

/--
Consequently the full-minus-core mass loss is bounded solely by the
reciprocal-mass increment; the zero-count taper correction only decreases it.
-/
theorem positiveFaceMass_sub_core_le_reciprocal_increment (H : ℕ) :
    (positiveFaceWeightedPacket H).mass - faceCoreMass H ≤
      criticalReciprocalMass (faceHeight H) -
        criticalReciprocalMass (faceCoreHeight H) := by
  rw [positiveFaceMass_sub_core_exact]
  have hcount :
      criticalZeroCount (faceCoreHeight H) ≤
        criticalZeroCount (faceHeight H) := by
    let eZero : ZetaCriticalZeroUpToHeight (faceCoreHeight H) ↪
        ZetaCriticalZeroUpToHeight (faceHeight H) :=
      { toFun := fun s => ⟨s.1, ⟨s.property.1, s.property.2.1,
          s.property.2.2.1,
          s.property.2.2.2.trans (faceCoreHeight_le_faceHeight H)⟩⟩
        inj' := fun a b hab => Subtype.ext (congrArg Subtype.val hab) }
    let eOcc : ZetaCriticalOccurrenceUpToHeight (faceCoreHeight H) ↪
        ZetaCriticalOccurrenceUpToHeight (faceHeight H) :=
      { toFun := fun o => ⟨eZero o.1, o.2⟩
        inj' := by
          intro a b hab
          apply Sigma.ext
          · exact eZero.injective (congrArg Sigma.fst hab)
          · simpa using congrArg Sigma.snd hab }
    have hcard :
        Fintype.card (ZetaCriticalOccurrenceUpToHeight (faceCoreHeight H)) ≤
          Fintype.card (ZetaCriticalOccurrenceUpToHeight (faceHeight H)) :=
      Fintype.card_le_of_injective eOcc eOcc.injective
    have hcard_eq (T : ℝ) :
        Fintype.card (ZetaCriticalOccurrenceUpToHeight T) =
          criticalZeroCount T := by
      unfold ZetaCriticalOccurrenceUpToHeight criticalZeroCount
      rw [Fintype.card_sigma]
      simp
    rw [hcard_eq (faceCoreHeight H), hcard_eq (faceHeight H)] at hcard
    exact hcard
  have hcast :
      (criticalZeroCount (faceCoreHeight H) : ℝ) ≤
        criticalZeroCount (faceHeight H) := by
    exact_mod_cast hcount
  have hT : 0 < faceHeight H := faceHeight_pos H
  have hcorr :
      0 ≤
        2 * ((criticalZeroCount (faceHeight H) : ℝ) -
          (criticalZeroCount (faceCoreHeight H) : ℝ)) / faceHeight H := by
    positivity
  linarith

/-- The upper finite-mass bridge is theoremic from the exact identity. -/
theorem faceCoreMassUpperBridge :
    FaceCoreMassUpperBridge := by
  intro H
  rw [faceCoreMass_exact]
  have hcount :
      0 ≤ 2 * (criticalZeroCount (faceCoreHeight H) : ℝ) / faceHeight H := by
    positivity
  linarith

/-- The lower finite-mass bridge is equality, hence theoremic. -/
theorem faceCoreMassLowerBridge :
    FaceCoreMassLowerBridge := by
  intro H
  rw [faceCoreMass_exact]

/-- The complete finite mass bridge has no remaining input. -/
theorem faceCoreFiniteMassBridge :
    FaceCoreFiniteMassBridge :=
  ⟨faceCoreMassUpperBridge, faceCoreMassLowerBridge⟩

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
