import MontgomeryTheoremPackage.Spine.Core

/-! WA02: A-Tierable positive-extremal recurrence work interface. -/

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA02_MONTGOMERY_POSITIVE_RECURRENCE

/-- Cofinal positive excursions up to every positive error. -/
def Holds (ψ : PrimeCountingProfile) : Prop :=
  CofinallyGEAtTop (normalizedPrimeError ψ) montgomeryConstant

end WA02_MONTGOMERY_POSITIVE_RECURRENCE
end Spine

/-- Public compatibility name retained from the first compiled declaration. -/
abbrev WA_MONTGOMERY_POSITIVE_RECURRENCE (ψ : PrimeCountingProfile) : Prop :=
  Spine.WA02_MONTGOMERY_POSITIVE_RECURRENCE.Holds ψ

end MontgomeryTheoremPackage
