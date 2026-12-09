import MontgomeryTheoremPackage.Spine.WA03_MONTGOMERY_NEGATIVE_RECURRENCE.SUB_PACKAGE_MAIN

/-!
# WX03: negative-recurrence provider contract

This endpoint packages an unresolved research route whose output is the exact
A-Tierable WA03 negative-recurrence statement.  It remains separate from WX02
unless a later theorem supplies a valid sign-transfer or phase-reversal bridge.
-/

namespace MontgomeryTheoremPackage
namespace Spine
namespace WX03_MONTGOMERY_NEGATIVE_RECURRENCE_PROVIDER

/-- Opaque WX provider contract discharging WA03 for the selected profile. -/
structure Holds (ψ : PrimeCountingProfile) : Prop where
  supply : WA_MONTGOMERY_NEGATIVE_RECURRENCE ψ

/-- The formal WX03 -> WA03 transport. -/
theorem to_WA {ψ : PrimeCountingProfile} (h : Holds ψ) :
    WA_MONTGOMERY_NEGATIVE_RECURRENCE ψ :=
  h.supply

end WX03_MONTGOMERY_NEGATIVE_RECURRENCE_PROVIDER
end Spine
end MontgomeryTheoremPackage
