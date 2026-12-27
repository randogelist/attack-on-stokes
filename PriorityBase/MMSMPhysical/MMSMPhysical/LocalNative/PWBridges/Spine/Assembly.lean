import MMSMPhysical.LocalNative.PWBridges.Spine.Clock
import MMSMPhysical.LocalNative.PWBridges.Spine.Periodic
import MMSMPhysical.LocalNative.PWBridges.Spine.Prefix

/-! Assemble the r12 tests while keeping the remaining spatial data explicit. -/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Set
open scoped ENNReal ContDiff Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.PWBridges
open CXCore Deterministic
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω] {M : Chart d Ω}

/-- Both native charts supply the wave law. The graph path is given
by the premises of the original TimeTests. -/
theorem timeTests (P : ProductFacts M) (ν : MMSM.RealViscosity) (hd : 2 ≤ d)
    (wave : Translation.AdditiveWave M) : TimeTests P ν := by
  intro s δ _ hδ b _ y eq z hy hz hm
  have cz : ContinuousOn z (Icc s (s+δ)) := by
    simpa only [Chart.higher_zero] using hm 0
  exact ⟨spatial_rate P ν wave hz, Clock.projected hd hδ b y eq hy cz⟩

/-- Existence of this record is a separate problem.
The original two r12 records are never assumed. -/
structure AnalyticData where
  transform : ∀ d : ℕ, 2 ≤ d → WholeTransform d
  datum : ∀ d : ℕ, 2 ≤ d → DatumLift d
  modes : ∀ (d : ℕ) (hd : 2 ≤ d) (ν : MMSM.RealViscosity), PeriodicModes hd ν
  torusObs : ∀ (d : ℕ) (hd : 2 ≤ d), TorusObservation (TP d hd)
  torusForce : ∀ (d : ℕ) (hd : 2 ≤ d) (ν : MMSM.RealViscosity), TorusForce (torusObs d hd) ν
  wholeObs : ∀ (d : ℕ) (hd : 2 ≤ d), WholeObservation (WP d hd)
  wholeForce : ∀ (d : ℕ) (hd : 2 ≤ d) (ν : MMSM.RealViscosity), WholeForce (wholeObs d hd) ν
  fourier : FourierFamily
  dense : ∀ {d : ℕ}, 2 ≤ d → Dense (laplaceTests d)
  loc : WholeLocal

namespace AnalyticData

def family (a : AnalyticData) : DecoderFamily :=
  (a.fourier.canonical a.loc a.wholeObs a.wholeForce).toDecoderFamily

def physical (a : AnalyticData) : PhysicalTests where
  initial d hd := wholeInitial hd (a.transform d hd) (a.datum d hd)
  periodic d hd ν :=
    ⟨(a.modes d hd ν).equations, timeTests (TP d hd) ν hd (Translation.periodic_wave d),
      torusTests (a.torusObs d hd) (a.torusForce d hd ν)⟩
  whole d hd ν :=
    ⟨decoderEquations a.family hd ν (a.transform d hd),
      timeTests (WP d hd) ν hd (Translation.whole_wave d),
      wholeTests (a.wholeObs d hd) (a.wholeForce d hd ν)⟩

/-- Reuse the pressure test at the origin on a longer prefix. -/
theorem whole (a : AnalyticData) : WholeFacts :=
  decoderWholeFactsViaOutput a.family a.dense a.loc
    (fun d hd ν => (a.physical.whole d hd ν).output)

end AnalyticData
end MMSMPhysical.LocalNative.PWBridges
end
