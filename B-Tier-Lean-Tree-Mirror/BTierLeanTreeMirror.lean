import BTierLeanTreeMirror.Core
import BTierLeanTreeMirror.Native
import BTierLeanTreeMirror.Routes
import BTierLeanTreeMirror.Assembly
import BTierLeanTreeMirror.SourceMap

/-!
# B-Tier Lean Tree Mirror

Single import for the reparsed B-Tier MMSM goal tree.

This library is a collision-free contract mirror. It does not duplicate the
project's theorem declarations and does not assert that any native analytical
cell is closed. `AllDimensionsAssembly.closes` is the purely logical capstone:
constructing one `CellAssembly` for every dimension, domain and positive
viscosity yields the corresponding soundness-and-full-mass MMSM claims.
-/
