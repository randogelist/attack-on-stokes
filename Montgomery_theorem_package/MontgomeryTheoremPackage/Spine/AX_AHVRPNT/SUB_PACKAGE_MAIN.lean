import MontgomeryTheoremPackage.Spine.Core

/-! Frozen AHVRPNT AX interface for the Montgomery receiver. -/

namespace MontgomeryTheoremPackage
namespace Spine
namespace AX_AHVRPNT

/-- The folder-level wrapper for the accepted AHVRPNT proposition. -/
abbrev Holds (statement : Prop) : Prop := statement

/-- Package a supplied AHVRPNT proof into the AX interface. -/
theorem of_proof {statement : Prop} (h : statement) : Holds statement := h

/-- Read the underlying AHVRPNT proof from the AX interface. -/
theorem to_proof {statement : Prop} (h : Holds statement) : statement := h

end AX_AHVRPNT
end Spine
end MontgomeryTheoremPackage
