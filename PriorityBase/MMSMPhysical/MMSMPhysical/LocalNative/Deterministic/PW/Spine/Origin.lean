import MMSMPhysical.LocalNative.Deterministic.PW.Spine.ForceControl
import MMSMPhysical.LocalNative.Deterministic.PW.Spine.Quadratic

/-!
W06. Test the physical derivative against each bounded angular band.
The native time upgrade then supplies every higher derivative on the
closed prefix, including the initial endpoint. The pressure only needs
one of those orders.
-/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set FourierTransform
open scoped ENNReal Interval ContDiff Topology InnerProductSpace FourierTransform
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

namespace MMSMPhysical.LocalNative.Deterministic.PW
open Competitors Band CXCore
variable {d : ℕ}
variable {H R : ℝ} {a : Euclidean.Datum d} {u : Euclidean.Velocity d} {p : Euclidean.Pressure d}

theorem high_timeFacts (hd : 2 ≤ d) (ν : MMSM.RealViscosity) (hH : 0 < H)
    (sol : Euclidean.Evolution ν.val a u p (ENNReal.ofReal H))
    (hdv : ∀ t ∈ Ico (0 : ℝ) H,
      HasDerivWithinAt (classOn H u) (forceClass ν.val H u t) (Ici 0) t)
    (hR : R ∈ Ioo (0 : ℝ) H) :
    TimeFacts (WP d hd) ν 0 R (fun t => (wholeModel d hd).high (u t)) := by
  let z := fun t => (wholeModel d hd).high (u t)
  have incl : Icc (0 : ℝ) R ⊆ Ico 0 H := fun _ h => ⟨h.1,h.2.trans_lt hR.2⟩
  have hz (t : ℝ) (ht : t ∈ Icc (0 : ℝ) R) : z t ∈ (angular d).smoothCore ∧
      wholeVelocity (z t) = u t := Recovery.snapshot hd hH sol (incl ht)
  change TimeFacts (WP d hd) ν 0 R z
  refine ⟨spatialRate (WP d hd) ν hd (Translation.whole_wave d) (s := 0) (T := R) (z := z)
    (fun s hs => (hz s hs).1),?_⟩
  intro n t ht
  have ht' : t ∈ Icc (0 : ℝ) R := ⟨ht.1.le,ht.2.le⟩
  let L := (twice (angular d)).comp (bandMap d n)
  have hc : ∀ r ∈ Icc (0 : ℝ) R,
      L (classOn H u r) = B (angular d) n (twice (angular d) (z r)) := by
    intro r hr
    change twice (angular d) (bandMap d n (classOn H u r)) = _
    rw [Recovery.band_velocity hd hH sol (incl hr) n]
    exact twice_comm (angular d) (Band.weight (angular d) n) (z r)
  have he : L (forceClass ν.val H u t) = B (angular d) n (timeRHS (WP d hd) ν (z t)) :=
    Recovery.band_force hd ν hH sol (incl ht') n
  have dh := (hdv t (incl ht')).hasDerivAt (Ici_mem_nhds ht.1)
  have hL := L.hasFDerivAt.comp_hasDerivAt t dh
  apply (hL.congr_deriv he).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
  exact (hc r hr).symm

theorem origin (hd : 2 ≤ d) (ν : MMSM.RealViscosity) (hH : 0 < H)
    (sol : Euclidean.Evolution ν.val a u p (ENNReal.ofReal H))
    (hdv : ∀ t ∈ Ico (0 : ℝ) H,
      HasDerivWithinAt (classOn H u) (forceClass ν.val H u t) (Ici 0) t) :
    ContDiffOn ℝ ∞ (fun t => recoveredPressure u t 0) (Ico 0 H) := by
  have hc : ContinuousOn (classOn H u) (Ico 0 H) :=
    fun r hr => (hdv r hr).continuousWithinAt.mono (fun _ hx => hx.1)
  obtain ⟨m,Q,hQ⟩ := angularQuadratic hd
  intro t ht
  obtain ⟨R, htR, hRH⟩ := exists_between ht.2
  have hR : R ∈ Ioo (0 : ℝ) H := ⟨ht.1.trans_lt htR, hRH⟩
  let z := fun r => (wholeModel d hd).high (u r)
  have hz (r : ℝ) (hr : r ∈ Icc (0 : ℝ) R) : z r ∈ (angular d).smoothCore ∧
      wholeVelocity (z r) = u r := Recovery.snapshot hd hH sol (t := r) ⟨hr.1, hr.2.trans_lt hRH⟩
  have hy : ContDiffOn ℝ ∞ (fun r => (angular d).higher m (z r)) (Icc 0 R) :=
    (upgrade (M := angular d) (P := WP d hd) (ν := ν) (z := z) (s := 0) (T := R)
      le_rfl hR.1 (fun r hr => (hz r hr).1)
      (ForceControl.high_continuous hd ν sol hR hc) (high_timeFacts hd ν hH sol hdv hR)).1 m
  have hp : ContDiffOn ℝ ∞ (fun r => recoveredPressure u r 0) (Icc 0 R) := by
    apply ((Q.contDiff.comp_contDiffOn hy).clm_apply hy).congr
    intro r hr
    refine Eq.trans ?_ (hQ _ (hz r hr).1).symm
    change (𝓕⁻ (pressureModes (u r)) 0).re =
      (𝓕⁻ (pressureModes (wholeVelocity (z r))) 0).re
    rw [(hz r hr).2]
  apply (hp t ⟨ht.1,htR.le⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds htR)]
    with r hr hlt
  exact ⟨hr.1,le_of_lt hlt⟩

end MMSMPhysical.LocalNative.Deterministic.PW
end
