import MontgomeryTheoremPackage.Spine.WA04_MONTGOMERY_LOW_ZERO_ENVELOPE_TAIL.SUB_PACKAGE_MAIN

/-!
# WX01 compatibility bridge — closed

WX01 used to be an opaque structure containing WA01 directly.  It is no longer
an unresolved axiom-shaped input.  The compatibility name now aliases the exact
A-Tierable WA04 low-zero-envelope/tail interface, and the transport to WA01 is
a theorem.
-/

namespace MontgomeryTheoremPackage
namespace Spine
namespace WX01_MONTGOMERY_UNIFORM_BOUNDARY_PROVIDER

/-- Historical WX01 name retained only as a compatibility alias to WA04. -/
abbrev Holds (ψ : PrimeCountingProfile) : Prop :=
  WA04_MONTGOMERY_LOW_ZERO_ENVELOPE_TAIL.Holds ψ

/-- The now-theoremic WX01/WA04 -> WA01 transport. -/
theorem to_WA {ψ : PrimeCountingProfile} (h : Holds ψ) :
    WA_MONTGOMERY_UNIFORM_BOUNDARY ψ :=
  WA04_MONTGOMERY_LOW_ZERO_ENVELOPE_TAIL.to_WA01 h

end WX01_MONTGOMERY_UNIFORM_BOUNDARY_PROVIDER
end Spine
end MontgomeryTheoremPackage
