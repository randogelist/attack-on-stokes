import MontgomeryTheoremPackage.Spine.Receiver
import MontgomeryTheoremPackage.Spine.WX01_MONTGOMERY_UNIFORM_BOUNDARY_PROVIDER.SUB_PACKAGE_MAIN
import MontgomeryTheoremPackage.Spine.WX02_MONTGOMERY_POSITIVE_RECURRENCE_PROVIDER.SUB_PACKAGE_MAIN
import MontgomeryTheoremPackage.Spine.WX03_MONTGOMERY_NEGATIVE_RECURRENCE_PROVIDER.SUB_PACKAGE_MAIN

/-!
# AX/WX conditional Montgomery closure

The formal chain is

`AX01 + AX02 + WX01 + WX02 + WX03`
`  -> WA01 + WA02 + WA03`
`  -> MONTGOMERY_MAXIMAL_PNT`.

The WX structures are explicit opaque provider contracts.  This file proves the
conditional assembly only; it does not prove any provider mechanism.
-/

namespace MontgomeryTheoremPackage

/-- All frozen AX and unresolved WX inputs needed by the formal closure. -/
structure MontgomeryAXWXInputs
    (AHVRPNT RH : Prop) (ψ : PrimeCountingProfile) : Prop where
  ax01 : Spine.AX01_AHVRPNT.Holds AHVRPNT
  ax02 : Spine.AX02_RH.Holds RH
  wx01 : Spine.WX01_MONTGOMERY_UNIFORM_BOUNDARY_PROVIDER.Holds ψ
  wx02 : Spine.WX02_MONTGOMERY_POSITIVE_RECURRENCE_PROVIDER.Holds ψ
  wx03 : Spine.WX03_MONTGOMERY_NEGATIVE_RECURRENCE_PROVIDER.Holds ψ

/-- The theoremic middle leg: the three WX endpoints discharge WA01--WA03. -/
theorem montgomery_wx_to_wa_chain
    {ψ : PrimeCountingProfile}
    (hBoundary : Spine.WX01_MONTGOMERY_UNIFORM_BOUNDARY_PROVIDER.Holds ψ)
    (hPositive : Spine.WX02_MONTGOMERY_POSITIVE_RECURRENCE_PROVIDER.Holds ψ)
    (hNegative : Spine.WX03_MONTGOMERY_NEGATIVE_RECURRENCE_PROVIDER.Holds ψ) :
    WA_MONTGOMERY_UNIFORM_BOUNDARY ψ ∧
      WA_MONTGOMERY_POSITIVE_RECURRENCE ψ ∧
        WA_MONTGOMERY_NEGATIVE_RECURRENCE ψ :=
  ⟨Spine.WX01_MONTGOMERY_UNIFORM_BOUNDARY_PROVIDER.to_WA hBoundary,
    ⟨Spine.WX02_MONTGOMERY_POSITIVE_RECURRENCE_PROVIDER.to_WA hPositive,
      Spine.WX03_MONTGOMERY_NEGATIVE_RECURRENCE_PROVIDER.to_WA hNegative⟩⟩

/-- The complete formal AX/WX -> WA -> Montgomery chain. -/
theorem montgomery_ax_wx_chain
    {AHVRPNT RH : Prop}
    {ψ : PrimeCountingProfile}
    (h : MontgomeryAXWXInputs AHVRPNT RH ψ) :
    (WA_MONTGOMERY_UNIFORM_BOUNDARY ψ ∧
      WA_MONTGOMERY_POSITIVE_RECURRENCE ψ ∧
        WA_MONTGOMERY_NEGATIVE_RECURRENCE ψ) ∧
      MontgomeryMaximalPNT ψ := by
  have hWA := montgomery_wx_to_wa_chain h.wx01 h.wx02 h.wx03
  have hTarget : MontgomeryMaximalPNT ψ :=
    MONTGOMERY_MAXIMAL_PNT h.ax01 h.ax02 hWA.1 hWA.2.1 hWA.2.2
  exact ⟨hWA, hTarget⟩

/-- Public capstone: the enumerated AX and WX endpoints conditionally close. -/
theorem MONTGOMERY_AX_WX_CONDITIONAL_CLOSURE
    {AHVRPNT RH : Prop}
    {ψ : PrimeCountingProfile}
    (h : MontgomeryAXWXInputs AHVRPNT RH ψ) :
    MontgomeryMaximalPNT ψ :=
  (montgomery_ax_wx_chain h).2

end MontgomeryTheoremPackage
