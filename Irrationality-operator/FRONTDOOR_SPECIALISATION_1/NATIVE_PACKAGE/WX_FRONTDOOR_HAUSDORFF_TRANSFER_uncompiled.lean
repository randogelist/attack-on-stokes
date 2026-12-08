import FRONTDOOR_SPECIALISATION_1.NATIVE_PACKAGE.BRIDGE_WX07_WX08.SUB_PACKAGE_MAIN
import Frontdoor.ConcreteScaleLimit

/-!
WX08: transfer null sets of the actual FRONTDOOR digit product law to
critical Hausdorff-null sets using the certified parent prefix scale.
No algebraic independence conclusion occurs in this hypothesis.
-/
noncomputable section
open MeasureTheory
namespace NumberTheory.FrontdoorSpecialisation1

open NumberTheory.Frontdoor

def WX_FRONTDOOR_HAUSDORFF_TRANSFER : Prop :=
  ∀ (b : ℕ) (hb : 2 ≤ b) (s : ℝ), 0 < s → s < 1 →
    ∀ E : Set (DigitCode b s), codeLaw b hb s E = 0 →
      Measure.hausdorffMeasure s (codeValue b s '' E) = 0

end NumberTheory.FrontdoorSpecialisation1
