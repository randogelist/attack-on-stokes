import OddZetaConditional.Zeta3Native.NativeReceiver
import OddZetaConditional.Zeta3Native.NativeLiteralBridge

/-!
# AHVR arithmetic provider for the native zeta-three receiver

The literal principal raw estimate supplies a one-sided finite-sum budget and
then the exact denominator interface. The attached receiver needs only cofinal
good denominator indices. No ordinary prime-counting theorem, StrongPNT adapter,
sharp donor package, or additional project axiom is imported here.

The raw input is the conclusion of the historical conditional AHVR arithmetic
component. This module does not claim to attach that historical provider or
discharge its AHVR hypothesis.
-/

set_option autoImplicit false
noncomputable section

open Filter Topology
open AttackOnZeta.Zeta3Framework.NativeArithmetic

namespace Zeta3Native.NativeAHVR

/-- AHVR supplies every exponential denominator budget with positive logarithmic margin. -/
theorem eventualDenominatorBound_of_principalAHVR {a : ℝ}
    (ha : 0 < a) (hmargin : 1 < Real.log a / 3)
    (hAHVR : ExplicitEnvelope.SquareRootErrorBound FiniteArithmetic.psi) :
    NativeReceiver.EventualDenominatorBound a := by
  have hε : 0 < Real.log a / 3 - 1 := by linarith
  have hlinear := ExplicitEnvelope.eventually_le_linear_of_squareRootErrorBound
    hAHVR (Real.log a / 3 - 1) hε
  apply NativeReceiver.eventualDenominatorBound_of_eventual_psi_budget
    (c := Real.log a / 3) ha (by linarith)
  filter_upwards [hlinear] with x hx
  calc
    FiniteArithmetic.psi x ≤ (1 + (Real.log a / 3 - 1)) * x := hx
    _ = (Real.log a / 3) * x := by ring

/-- The literal raw estimate feeds the same denominator budget through a proved identity. -/
theorem eventualDenominatorBound_of_rawCharacterEstimate {a : ℝ}
    (ha : 0 < a) (hmargin : 1 < Real.log a / 3)
    (hRaw : RawCharacterEstimate (1 : DirichletCharacter ℂ 1)) :
    NativeReceiver.EventualDenominatorBound a :=
  eventualDenominatorBound_of_principalAHVR ha hmargin
    (squareRootErrorBound_of_rawCharacterEstimate hRaw)

/-- A concrete cofinal base-21 provider, using only the principal arithmetic input. -/
theorem cofinalTwentyoneDenominatorBound_of_rawCharacterEstimate
    (hRaw : RawCharacterEstimate (1 : DirichletCharacter ℂ 1)) :
    NativeReceiver.CofinalDenominatorBound (21 : ℝ) :=
  NativeReceiver.cofinalDenominatorBound_of_eventual
    (eventualDenominatorBound_of_rawCharacterEstimate (by norm_num)
      NativeReceiver.one_lt_log_twentyone_div_three hRaw)

/-- All retained Beukers facts are supplied by source proofs in the concrete receiver. -/
theorem irrational_of_rawCharacterEstimate
    (hRaw : RawCharacterEstimate (1 : DirichletCharacter ℂ 1)) :
    Irrational zetaThree :=
  NativeReceiver.irrational_of_cofinal_twentyone_denominator
    (cofinalTwentyoneDenominatorBound_of_rawCharacterEstimate hRaw)

end Zeta3Native.NativeAHVR
