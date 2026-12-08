# AX05 native closure candidate

Status: PREPARED_UNCOMPILED (no native result asserted).
Base: `4832063afad10712d17df3f38d05809f0b6e5b85`.
Frozen target: `NumberTheory.FrontdoorSpecialisation2.ax05_native :
AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE`.

Both explicit sub-axioms have theorem-body candidates:

* `ax05_subax_weight_lower_native`: parent eventual clipping and ceiling.
* `ax05_subax_denom_geometric_native`: actual cubic denominator,
  positive interior exponent, and geometric squeeze.

For fixed b, sigma, N let a=b^(-exponent sigma). Then 0<a<1.
Eventually n*n<=3^(n+1) and N^2*a^n<1/2. Hence
N^(2*n)/q_n^exponent sigma <= N^(2*n)*a^(n*n)
= (N^2*a^n)^n <= (1/2)^n.
This is the precise denominator sub-axiom, independent of weights.
The conditional bridge and actual maximal-digit series/tail theorems
then assemble the unchanged receiver with no extra theorem parameters.

The original unrestricted-N helper signatures and conditional receiver
signatures are retained. The standalone NativeMain imports only the
local native endpoint rather than the unrelated top-level Dirichlet
receiver. The existing public SUB_PACKAGE_MAIN facade still exports
the original FDSP2 receiver import and ax05_native through the old
main-endpoints path. No other AX or global FDSP2 source is edited.

Package: Irrationality-operator.
Target: +FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE.NativeMain_uncompiled:leanArts.
Assigned worker: leaner-e-05.
No local Lean/Lake/kernel execution, explicit hashing, provider pin
adoption or certification. Native closure is not asserted until
matching evidence is available.
