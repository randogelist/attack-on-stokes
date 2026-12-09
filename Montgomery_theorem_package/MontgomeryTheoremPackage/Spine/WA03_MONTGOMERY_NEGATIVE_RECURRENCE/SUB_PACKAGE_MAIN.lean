import MontgomeryTheoremPackage.Spine.Core

/-! WA03: A-Tierable negative-extremal recurrence work interface. -/

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA03_MONTGOMERY_NEGATIVE_RECURRENCE

/-- Cofinal negative excursions up to every positive error. -/
def Holds (ψ : PrimeCountingProfile) : Prop :=
  CofinallyLEAtTop (normalizedPrimeError ψ) (-montgomeryConstant)

end WA03_MONTGOMERY_NEGATIVE_RECURRENCE
end Spine

/-- Public compatibility name retained from the first compiled declaration. -/
abbrev WA_MONTGOMERY_NEGATIVE_RECURRENCE (ψ : PrimeCountingProfile) : Prop :=
  Spine.WA03_MONTGOMERY_NEGATIVE_RECURRENCE.Holds ψ

end MontgomeryTheoremPackage
