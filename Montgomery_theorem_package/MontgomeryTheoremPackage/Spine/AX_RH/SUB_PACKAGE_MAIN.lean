import MontgomeryTheoremPackage.Spine.Core

/-! Frozen RH AX interface for the Montgomery receiver. -/

namespace MontgomeryTheoremPackage
namespace Spine
namespace AX_RH

/-- The folder-level wrapper for the accepted RH proposition. -/
abbrev Holds (statement : Prop) : Prop := statement

/-- Package a supplied RH proof into the AX interface. -/
theorem of_proof {statement : Prop} (h : statement) : Holds statement := h

/-- Read the underlying RH proof from the AX interface. -/
theorem to_proof {statement : Prop} (h : Holds statement) : statement := h

end AX_RH
end Spine
end MontgomeryTheoremPackage
