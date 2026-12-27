import MMSMPhysical.LocalNative.Deterministic.PW.Spine.Recovery

/-! P13 and P14 specialize the shared recovery to the native whole-space data. -/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.Deterministic.PW
open Competitors CXCore

theorem wholeEquations (d : ℕ) (hd : 2 ≤ d) (ν : MMSM.RealViscosity) :
    WholeEquations hd (WP d hd) ν where
  transform := wholeTransform d hd
  competitors := by
    intro a u p H sol R hR
    have hH := hR.1.trans hR.2
    have sub : Icc (0 : ℝ) R ⊆ Ico 0 H := fun _ h => ⟨h.1,h.2.trans_lt hR.2⟩
    let z := fun t => (wholeModel d hd).high (u t)
    have hz (t : ℝ) (ht : t ∈ Icc (0 : ℝ) R) :
        z t ∈ (angular d).smoothCore ∧ wholeVelocity (z t) = u t :=
      Recovery.snapshot hd hH sol (sub ht)
    refine ⟨z, hz, prefix_order (ν := ν) hd sol hR hz 1, ?_⟩
    intro n
    refine ⟨bandMap d n, fun t ht => Recovery.band_velocity hd hH sol (sub ht) n, ?_⟩
    intro t ht
    have ha : t ∈ Ico (0 : ℝ) H := sub ⟨ht.1.le,ht.2.le⟩
    simpa only [timeRHS,forcing,sub_eq_add_neg,z] using Recovery.band_force hd ν hH sol ha n

end MMSMPhysical.LocalNative.Deterministic.PW
end
