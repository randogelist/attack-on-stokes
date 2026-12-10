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
