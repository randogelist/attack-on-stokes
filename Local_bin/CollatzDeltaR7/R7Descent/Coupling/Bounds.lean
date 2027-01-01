-- Modified for the r7 source package. The module path and internal imports
-- use R7Descent in place of Level.Descent. The declarations are unchanged.
module

public import R7Descent.Coupling.Compression
public import R7Descent.Coupling.Mass
public import R7Descent.Coupling.Packing
public import R7Descent.Coupling.Extremes
public import R7Descent.Coupling.Holding
public import R7Descent.Coupling.Ties

/-! # Estimates used for compression and recovery -/

@[expose] public section

namespace Fuse
open Finset

theorem estimates : Bounds := ⟨valid_push,mass_step,mass_fair,packing⟩

end Fuse
end
