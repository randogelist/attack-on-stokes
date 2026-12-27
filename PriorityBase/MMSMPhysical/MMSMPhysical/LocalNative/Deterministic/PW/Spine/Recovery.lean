import MMSMPhysical.LocalNative.Deterministic.PW.Spine.AngularForce

/-!
Shared recovery for P14 and W02, W04–W06. Work with any physical datum.
On each active slice the same bounded map tests both the velocity and the
normalized force. The velocity identity holds at the initial time too.
-/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Set Filter FourierTransform
open scoped ENNReal Interval ContDiff Topology InnerProductSpace FourierTransform
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.Deterministic.PW
open Competitors Band CXCore
variable {d : ℕ} {H t : ℝ} {a : Euclidean.Datum d}
  {u : Euclidean.Velocity d} {p : Euclidean.Pressure d}

theorem slice {μ : ℝ} (hH : 0 < H)
    (sol : Euclidean.Evolution μ a u p (ENNReal.ofReal H))
    (t : ℝ) (ht : t ∈ Ico (0 : ℝ) H) : SliceBounds u t :=
  ⟨energyJets (regularSlice hH sol ht),pressureMoments (regularSlice hH sol ht)⟩

namespace Recovery

theorem snapshot (hd : 2 ≤ d) {μ : ℝ} (hH : 0 < H)
    (sol : Euclidean.Evolution μ a u p (ENNReal.ofReal H))
    (ht : t ∈ Ico (0 : ℝ) H) :
    (wholeModel d hd).high (u t) ∈ (angular d).smoothCore ∧
      wholeVelocity ((wholeModel d hd).high (u t)) = u t := by
  have hv := regularSlice hH sol ht
  have hj := (slice hH sol t ht).jets
  have hrep : (wholeModel d hd).Represented (u t) :=
    ⟨Competitors.lift hd hv hj d, lift_core hd hv hj, lift_decode hd hv hj⟩
  have e := (wholeModel d hd).identify (whole_core hd (wholeTransform d hd)) hrep
  exact ⟨e.1,e.2.1⟩

theorem band_velocity (hd : 2 ≤ d) {μ : ℝ} (hH : 0 < H)
    (sol : Euclidean.Evolution μ a u p (ENNReal.ofReal H))
    (ht : t ∈ Ico (0 : ℝ) H) (n : ℕ) :
    bandMap d n (classOn H u t) = B (angular d) n ((wholeModel d hd).high (u t)) := by
  obtain ⟨hx,ex⟩ := snapshot hd hH sol ht
  apply bandMap_eq hd n hx
  rw [ex]
  exact classOn_ae ht (velocity_mem hH sol ht)

theorem force_representation (hd : 2 ≤ d) (ν : MMSM.RealViscosity) (hH : 0 < H)
    (sol : Euclidean.Evolution ν.val a u p (ENNReal.ofReal H))
    (ht : t ∈ Ico (0 : ℝ) H) {w : (angular d).X} (hw : w ∈ (angular d).smoothCore)
    (he : twice (angular d) w = timeRHS (WP d hd) ν ((wholeModel d hd).high (u t))) :
    forceClass ν.val H u t =ᵐ[volume] wholeVelocity w := by
  obtain ⟨hx,ex⟩ := snapshot hd hH sol ht
  rw [native_angularForce hd ν _ hx w hw he,ex]
  exact (slice hH sol t ht).force_ae ν.val ht (smooth_velocity hH sol ht)

theorem band_force (hd : 2 ≤ d) (ν : MMSM.RealViscosity) (hH : 0 < H)
    (sol : Euclidean.Evolution ν.val a u p (ENNReal.ofReal H))
    (ht : t ∈ Ico (0 : ℝ) H) (n : ℕ) :
    twice (angular d) (bandMap d n (forceClass ν.val H u t)) =
      B (angular d) n (timeRHS (WP d hd) ν ((wholeModel d hd).high (u t))) := by
  obtain ⟨w,hw,he⟩ := static_rate hd ν (snapshot hd hH sol ht).1
  have hf := force_representation hd ν hH sol ht hw he
  rw [bandMap_eq hd n hw hf, twice_comm (angular d) (Band.weight (angular d) n),he]

end Recovery
end MMSMPhysical.LocalNative.Deterministic.PW
end
