# AHVRPNT unconditional amendment

[A21](../../LeanCutout/CompilePackets/AHVRPNT/AHVRPNTChecks/A21.lean) · [A28](../../LeanCutout/CompilePackets/AHVRPNT/AHVRPNTChecks/A28.lean) · [Lean assembly](../../LeanCutout/CompilePackets/AHVRPNT/AHVRPNTChecks/PriorityBase.lean)

For a primitive Dirichlet character at any nonzero modulus, a witness for that character suffices for both reconstructions. The global AHVR hypothesis supplies such a witness for every primitive character. At conductor one the existing principal witness supplies it unconditionally. [Character reconstruction theorem](CharacterReconstruction.lean)

To check the generalization from the repository root using the pinned AHVRPNT Lake package:

```sh
root=$(git rev-parse --show-toplevel)
cd "$root/LeanCutout/CompilePackets/AHVRPNT"
lake build +AHVRPNTChecks.PriorityBase
lake env lean "$root/PriorityBase/AHVRPNT/CharacterReconstruction.lean"
```
