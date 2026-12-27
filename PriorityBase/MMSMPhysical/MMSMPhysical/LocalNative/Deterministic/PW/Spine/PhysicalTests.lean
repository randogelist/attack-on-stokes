import MMSMPhysical.LocalNative.Deterministic.PW.Spine.Time
import MMSMPhysical.LocalNative.Deterministic.PW.Spine.TorusEquations
import MMSMPhysical.LocalNative.Deterministic.PW.Spine.TorusSymbol
import MMSMPhysical.LocalNative.Deterministic.PW.Spine.WholeEquations
import MMSMPhysical.LocalNative.Deterministic.PW.Spine.Output

/-! The two domains keep their native products, time scale and decoders. -/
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

def periodicInputs (d : ℕ) (hd : 2 ≤ d) (ν : MMSM.RealViscosity) :
    TorusInputs d hd ν where
  equations := torusEquations d hd ν (native_torusForce hd ν)
  time := timeTests (TP d hd) ν hd (Translation.periodic_wave d)
  output := torusTests d hd ν (native_torusForce hd ν)

def wholeInputs (d : ℕ) (hd : 2 ≤ d) (ν : MMSM.RealViscosity) :
    WholeInputs d hd ν where
  equations := wholeEquations d hd ν
  time := timeTests (WP d hd) ν hd (Translation.whole_wave d)
  output := wholeTests d hd ν

def physicalTests : PhysicalTests where
  initial := wholeInitial
  periodic := periodicInputs
  whole := wholeInputs

end MMSMPhysical.LocalNative.Deterministic.PW
end
