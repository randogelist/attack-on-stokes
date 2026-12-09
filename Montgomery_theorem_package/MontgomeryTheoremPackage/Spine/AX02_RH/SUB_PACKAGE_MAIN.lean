import MontgomeryTheoremPackage.Spine.Core

/-! AX02: frozen RH interface for the Montgomery receiver. -/

namespace MontgomeryTheoremPackage
namespace Spine
namespace AX02_RH

/-- The folder-level wrapper for the accepted RH proposition. -/
abbrev Holds (statement : Prop) : Prop := statement

/-- Package a supplied RH proof into the AX02 interface. -/
theorem of_proof {statement : Prop} (h : statement) : Holds statement := h

/-- Read the underlying RH proof from the AX02 interface. -/
theorem to_proof {statement : Prop} (h : Holds statement) : statement := h

end AX02_RH
end Spine
end MontgomeryTheoremPackage
