import MontgomeryTheoremPackage.Spine.Receiver
import MontgomeryTheoremPackage.Spine.WA04_MONTGOMERY_LOW_ZERO_ENVELOPE_TAIL.SUB_PACKAGE_MAIN
import MontgomeryTheoremPackage.Spine.WX01_MONTGOMERY_UNIFORM_BOUNDARY_PROVIDER.SUB_PACKAGE_MAIN
import MontgomeryTheoremPackage.Spine.WX02_MONTGOMERY_POSITIVE_RECURRENCE_PROVIDER.SUB_PACKAGE_MAIN
import MontgomeryTheoremPackage.Spine.WX03_MONTGOMERY_NEGATIVE_RECURRENCE_PROVIDER.SUB_PACKAGE_MAIN

/-!
# Historical compiled Montgomery compatibility closure

This module retains the previously compiled AX/WX receiver and its public
names for source compatibility and source-bound work-pass history.

The active B-Tier ordinary architecture is now the singular-root route

`AX02_RH + WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON`
`  -> WA04 + WA05`
`  -> WA01 + WA02 + WA03`
`  -> MONTGOMERY_MAXIMAL_PNT`.

WA07 is intentionally not faked here as an opaque `supply : target` wrapper.
The real Gibbs packet model and its transports to WA04/WA05 remain to be
formalized. Thus the declarations below are compatibility receivers, not the
current semantic frontier.
-/

namespace MontgomeryTheoremPackage

/-- Historical input bundle retained for compatibility. WX01 is now WA04 in disguise. -/
structure MontgomeryAXWXInputs
    (AHVRPNT RH : Prop) (ψ : PrimeCountingProfile) : Prop where
  ax01 : Spine.AX01_AHVRPNT.Holds AHVRPNT
  ax02 : Spine.AX02_RH.Holds RH
  wx01 : Spine.WX01_MONTGOMERY_UNIFORM_BOUNDARY_PROVIDER.Holds ψ
  wx02 : Spine.WX02_MONTGOMERY_POSITIVE_RECURRENCE_PROVIDER.Holds ψ
  wx03 : Spine.WX03_MONTGOMERY_NEGATIVE_RECURRENCE_PROVIDER.Holds ψ

/-- New frontier bundle after closing opaque WX01. -/
structure MontgomeryWX01ClosedInputs
    (AHVRPNT RH : Prop) (ψ : PrimeCountingProfile) : Prop where
  ax01 : Spine.AX01_AHVRPNT.Holds AHVRPNT
  ax02 : Spine.AX02_RH.Holds RH
  wa04 : Spine.WA04_MONTGOMERY_LOW_ZERO_ENVELOPE_TAIL.Holds ψ
  wx02 : Spine.WX02_MONTGOMERY_POSITIVE_RECURRENCE_PROVIDER.Holds ψ
  wx03 : Spine.WX03_MONTGOMERY_NEGATIVE_RECURRENCE_PROVIDER.Holds ψ

/-- Historical theoremic middle leg. -/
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

/-- The active middle leg after closing opaque WX01. -/
theorem montgomery_wx01_closed_to_wa_chain
    {ψ : PrimeCountingProfile}
    (hBoundary : Spine.WA04_MONTGOMERY_LOW_ZERO_ENVELOPE_TAIL.Holds ψ)
    (hPositive : Spine.WX02_MONTGOMERY_POSITIVE_RECURRENCE_PROVIDER.Holds ψ)
    (hNegative : Spine.WX03_MONTGOMERY_NEGATIVE_RECURRENCE_PROVIDER.Holds ψ) :
    WA_MONTGOMERY_UNIFORM_BOUNDARY ψ ∧
      WA_MONTGOMERY_POSITIVE_RECURRENCE ψ ∧
        WA_MONTGOMERY_NEGATIVE_RECURRENCE ψ :=
  ⟨Spine.WA04_MONTGOMERY_LOW_ZERO_ENVELOPE_TAIL.to_WA01 hBoundary,
    ⟨Spine.WX02_MONTGOMERY_POSITIVE_RECURRENCE_PROVIDER.to_WA hPositive,
      Spine.WX03_MONTGOMERY_NEGATIVE_RECURRENCE_PROVIDER.to_WA hNegative⟩⟩

/-- Historical AX/WX conditional chain, retained for compatibility. -/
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

/-- Historical public capstone. -/
theorem MONTGOMERY_AX_WX_CONDITIONAL_CLOSURE
    {AHVRPNT RH : Prop}
    {ψ : PrimeCountingProfile}
    (h : MontgomeryAXWXInputs AHVRPNT RH ψ) :
    MontgomeryMaximalPNT ψ :=
  (montgomery_ax_wx_chain h).2

/-- Public capstone with WX01 removed from the unresolved frontier. -/
theorem MONTGOMERY_WX01_CLOSED_CONDITIONAL_CLOSURE
    {AHVRPNT RH : Prop}
    {ψ : PrimeCountingProfile}
    (h : MontgomeryWX01ClosedInputs AHVRPNT RH ψ) :
    MontgomeryMaximalPNT ψ := by
  have hWA := montgomery_wx01_closed_to_wa_chain h.wa04 h.wx02 h.wx03
  exact MONTGOMERY_MAXIMAL_PNT h.ax01 h.ax02 hWA.1 hWA.2.1 hWA.2.2

end MontgomeryTheoremPackage
