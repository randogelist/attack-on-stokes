import LanglandsAssembly.AHVRPNTSharpCutoffClosure
import OddZetaConditional.Zeta3Native.ArithmeticInput

/-!
# Legacy sharp-AHVRPNT import path backed by the native provider

The former donor copied nineteen declarations from
`LanglandsAssembly.AHVRPNTSharpCutoffClosure`. They now come from that original
native module under their unchanged global names. This includes the literal
prime sums, response functions, reconstruction proposition, the two
differentiability theorems, and the standing sharp-reconstruction hypothesis.
The arithmetic import preserves this entry point's existing raw-arithmetic
visibility and shares the single native `twistCoeff` declaration.

In particular, `LanglandsAssembly.AHVRPNTSharpCutoff.ahvrpntUnconditional` remains
the user's standing assumption of `AHVRPNT_UNCONDITIONAL`. This forwarding
module neither declares another axiom nor supplies a historical full-AHVR
premise. The assumed sharp endpoint is not promoted to an unconditional proof.

The replaced donor originated from `AHVRPNTSharpCutoffClosure.lean` at
`2ee776e74c45f7ac65e15591e3def12dedebbdbd`. Its nineteen declarations were compared
against the native provider at the stage-six source
`8323dcc38c842d13876be6f601099d4c5e0164d6`, with the shared arithmetic-coefficient
extraction applied, before preparing this replacement.
-/
