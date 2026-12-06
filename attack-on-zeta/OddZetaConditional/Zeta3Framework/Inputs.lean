import OddZetaConditional.Donors.HistoricalNativeAxioms
import OddZetaConditional.Donors.SharpAHVRPNT

/-!
Selected project inputs for the progressive ζ(3) framework spine.

These declarations reuse existing explicit project axioms. They add no new
axiom and assert no replacement irrationality theorem. In particular, the
abstract PrincipalAHVR selector is not the literal full-character
AHVR.ArithmeticHilbertVectorResolvent input of the historical raw-estimate
theorem. The literal denominator and spectral bridges remain separate work.

The original unconditional package does not import this module.
Status: prepared source; no native work-check result for this module.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.Zeta3Framework.Inputs

abbrev principalAHVR : LanglandsAssembly.PrincipalAHVR :=
  LanglandsAssembly.ATierableAxiomEndpoints.principalAHVREndpoint

abbrev principalAHVRPNT : LanglandsAssembly.PrincipalAHVRPNT :=
  LanglandsAssembly.ATierableAxiomEndpoints.principalAHVRPNTEndpoint

abbrev hvrResolvent : LanglandsAssembly.HVRPositiveResolvent :=
  LanglandsAssembly.ATierableAxiomEndpoints.hvrResolventEndpoint

abbrev hvrBernstein : LanglandsAssembly.HVRBernsteinGrowth :=
  LanglandsAssembly.ATierableAxiomEndpoints.hvrBernsteinEndpoint

abbrev qqrh : LanglandsAssembly.QQRHIdentification :=
  LanglandsAssembly.ATierableAxiomEndpoints.qqrhEndpoint

theorem sharpAHVRPNT :
    LanglandsAssembly.AHVRPNTSharpCutoff.AHVRPNT_UNCONDITIONAL :=
  LanglandsAssembly.AHVRPNTSharpCutoff.ahvrpntUnconditional

theorem rh_of_qqrh (h : LanglandsAssembly.QQRHIdentification) :
    _root_.RiemannHypothesis :=
  h.rh_iff_allSlope.mpr h.allSlope

theorem selectedRH : _root_.RiemannHypothesis :=
  rh_of_qqrh qqrh

end AttackOnZeta.Zeta3Framework.Inputs
