/- Adapted from Level.Descent.Coupling.Bounds by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Coupling.Compression
public import FrozenDescent.Coupling.Mass
public import FrozenDescent.Coupling.Packing
public import FrozenDescent.Coupling.Extremes
public import FrozenDescent.Coupling.Holding
public import FrozenDescent.Coupling.Ties

/-! # Estimates used for compression and recovery -/

@[expose] public section

namespace Fuse
open Finset

theorem estimates : Bounds := ⟨valid_push,mass_step,mass_fair,packing⟩

end Fuse
end
