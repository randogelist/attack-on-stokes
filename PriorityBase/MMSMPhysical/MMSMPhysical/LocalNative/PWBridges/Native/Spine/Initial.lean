import MMSMPhysical.LocalNative.PWBridges.Spine.Readout
import MMSMPhysical.LocalNative.Deterministic.PW.Spine.Initial

/-! The transform theorem supplies angular normalization. The entry at
order d is continuous on the actual Fréchet space of solenoidal data. -/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.PWBridges.Native
open CXCore Deterministic

theorem transform (d : ℕ) (hd : 2 ≤ d) : WholeTransform d :=
  PW.wholeTransform d hd

def datum (d : ℕ) (hd : 2 ≤ d) : DatumLift d where
  Z := PW.SchwartzEntry.entry hd d
  core := PW.SchwartzEntry.smooth hd
  inversion := fun a => PW.SchwartzEntry.decode hd a

/-- The state in the datum lift agrees with the high state of the
physical model, so the two ways of entering the chart agree at time zero. -/
theorem datum_high (d : ℕ) (hd : 2 ≤ d) (a : WholeCore d) :
    (wholeModel d hd).high (fun x => (wholeInput a).value x) = (datum d hd).Z a :=
  PW.SchwartzEntry.high_eq hd a

theorem initial (d : ℕ) (hd : 2 ≤ d) : InitialFacts (wholeModel d hd) :=
  PWBridges.wholeInitial hd (transform d hd) (datum d hd)

end MMSMPhysical.LocalNative.PWBridges.Native
end
