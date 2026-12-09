import MontgomeryTheoremPackage.Spine.AX_AHVRPNT.SUB_PACKAGE_MAIN
import MontgomeryTheoremPackage.Spine.AX_RH.SUB_PACKAGE_MAIN
import MontgomeryTheoremPackage.Spine.WA_MONTGOMERY_UNIFORM_BOUNDARY.SUB_PACKAGE_MAIN
import MontgomeryTheoremPackage.Spine.WA_MONTGOMERY_POSITIVE_RECURRENCE.SUB_PACKAGE_MAIN
import MontgomeryTheoremPackage.Spine.WA_MONTGOMERY_NEGATIVE_RECURRENCE.SUB_PACKAGE_MAIN

/-!
# Montgomery spine receiver

The frozen AX inputs are carried explicitly. The actual extremal content is
isolated in three exact A-Tierable WA inputs.
-/

namespace MontgomeryTheoremPackage

/-- Exact AX/WA normal form for the ordinary Montgomery declaration. -/
theorem montgomery_ax_wa_normal_form (ψ : PrimeCountingProfile) :
    MontgomeryMaximalPNT ψ ↔
      WA_MONTGOMERY_UNIFORM_BOUNDARY ψ ∧
        WA_MONTGOMERY_POSITIVE_RECURRENCE ψ ∧
          WA_MONTGOMERY_NEGATIVE_RECURRENCE ψ := by
  constructor
  · intro h
    exact ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩
  · intro h
    exact ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩

/--
The conditional Montgomery declaration assembled from the organized spine.

The theorem does not prove either frozen AX statement or any WA provider.
-/
theorem MONTGOMERY_MAXIMAL_PNT
    {AHVRPNT RH : Prop}
    (_hAHVRPNT : Spine.AX_AHVRPNT.Holds AHVRPNT)
    (_hRH : Spine.AX_RH.Holds RH)
    {ψ : PrimeCountingProfile}
    (hBoundary : WA_MONTGOMERY_UNIFORM_BOUNDARY ψ)
    (hPositive : WA_MONTGOMERY_POSITIVE_RECURRENCE ψ)
    (hNegative : WA_MONTGOMERY_NEGATIVE_RECURRENCE ψ) :
    MontgomeryMaximalPNT ψ :=
  (montgomery_ax_wa_normal_form ψ).2
    ⟨hBoundary, ⟨hPositive, hNegative⟩⟩

end MontgomeryTheoremPackage
