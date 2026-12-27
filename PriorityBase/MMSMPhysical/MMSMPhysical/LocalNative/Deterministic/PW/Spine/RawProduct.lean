import MMSMPhysical.LocalNative.Deterministic.PW.Spine.Convolution
import MMSMPhysical.LocalNative.Deterministic.PW.Spine.Jets
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set FourierTransform
open scoped ENNReal Interval ContDiff Topology InnerProductSpace FourierTransform
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.LocalNative.Deterministic.PW
open CXCore
variable {d : ℕ}

open AttackOnStokes.Bridges.EuclideanSobolev
open scoped Real
local notation "X" => Euclidean.Space d

def pairMode (v : Euclidean.Field d) (i j : Fin d) : X → ℂ :=
  𝓕 (fun y : X => ((v y i * v y j : ℝ) : ℂ))

theorem core_regular (hd : 2 ≤ d) {x : (angular d).X}
    (hx : x ∈ (angular d).smoothCore) : RegularSlice (wholeVelocity x) := by
  obtain ⟨hv,_⟩ := wholeTransform d hd x hx
  exact ⟨Solenoidal.smooth hd hx, Solenoidal.div hd hx, hv,
    fun m => (AngularMoment.bound hd (wholeTransform d hd) m x hx).trans_lt
      ENNReal.ofReal_lt_top⟩

theorem reflect_preserving (k : X) :
    MeasurePreserving (fun s : X => k-s) volume volume := by
  simpa only [Function.comp_def,sub_eq_add_neg] using
    (measurePreserving_add_left volume k).comp (Measure.measurePreserving_neg volume)

theorem raw_integrable (x : (angular d).X) (i j : Fin d) (k : X) :
    Integrable (fun s => Cycles.raw x i s * Cycles.raw x j (k-s)) :=
  (Cycles.raw_mem x i).integrable_mul
    ((Cycles.raw_mem x j).comp_measurePreserving (reflect_preserving k))

theorem input_raw (hd : 2 ≤ d) {x : (angular d).X} (hx : x ∈ (angular d).smoothCore)
    (i : Fin d) :
    fourierField (Angular.input (wholeVelocity x) (core_regular hd hx).finite) i
      =ᵐ[volume] Cycles.raw x i := by
  obtain ⟨hv,_,_,_,hc⟩ := wholeTransform d hd x hx
  have he := (Cycles.toAngular d).quasiMeasurePreserving.ae (AngularMoment.recover hd x hv hc)
  filter_upwards [he] with k hk
  have hi := congrArg (fun y : Fiber d => y i) hk
  change fourierField (Angular.input (wholeVelocity x) hv) i ((2 * π)⁻¹ • ((2 * π) • k)) =
    Cycles.raw x i k at hi
  rwa [inv_smul_smul₀ (by positivity : 2 * π ≠ 0)] at hi

theorem raw_product (hd : 2 ≤ d) {x : (angular d).X} (hx : x ∈ (angular d).smoothCore)
    (i j : Fin d) (k : X) :
    pairMode (wholeVelocity x) i j k = ∫ s, Cycles.raw x i s * Cycles.raw x j (k-s) := by
  have hr := core_regular hd hx
  unfold pairMode
  rw [Pairing.product _ hr.finite (fun l => (JetAnalysis.transform_moments hr l).integrable)]
  apply integral_congr_ae
  filter_upwards [input_raw hd hx i,
    (reflect_preserving k).quasiMeasurePreserving.ae (input_raw hd hx j)] with s h₁ h₂
  exact congrArg₂ (· * ·) h₁ h₂

end MMSMPhysical.LocalNative.Deterministic.PW
end
