import MontgomeryTheoremPackage.Spine.Core

/-! WA01: A-Tierable uniform-boundary work interface. -/

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA01_MONTGOMERY_UNIFORM_BOUNDARY

/-- Both eventual sharp boundary inequalities for the normalized error. -/
def Holds (ψ : PrimeCountingProfile) : Prop :=
  EventuallyLEAtTop (normalizedPrimeError ψ) montgomeryConstant ∧
    EventuallyGEAtTop (normalizedPrimeError ψ) (-montgomeryConstant)

end WA01_MONTGOMERY_UNIFORM_BOUNDARY
end Spine

/-- Public compatibility name retained from the first compiled declaration. -/
abbrev WA_MONTGOMERY_UNIFORM_BOUNDARY (ψ : PrimeCountingProfile) : Prop :=
  Spine.WA01_MONTGOMERY_UNIFORM_BOUNDARY.Holds ψ

end MontgomeryTheoremPackage
