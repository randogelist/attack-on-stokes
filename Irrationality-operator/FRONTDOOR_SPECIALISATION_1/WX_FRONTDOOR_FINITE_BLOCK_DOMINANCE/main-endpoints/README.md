# WX06 main-endpoints

Canonical facade: [Endpoint_uncompiled.lean](Endpoint_uncompiled.lean).
It imports the five numbered supplications; downstream callers need only this
one facade to use the constructed WX06 record and the scalar-null receiver.

| Public declaration | Output |
|---|---|
| wxFiniteBlockDominance_of_supplications | The unchanged WX_FRONTDOOR_FINITE_BLOCK_DOMINANCE P ν record |
| wx06_scalar_bad_null_of_supplications | Scalar-test nullity on the same prime measure family, using WX05 |

The constructor uses the actual alphabet growth and Archimedean proof candidates,
the native Schwartz–Zippel bound, and the quantitative product transfer.
Its exact remaining input propositions are WX06BlockPolynomial P ν and
WX06BlockResampling P ν. Neither proposition asserts WX06 or scalar nullity.

No new global axiom or placeholder proof is introduced. The existing
Input_uncompiled.lean and top-level conditional receiver remain unchanged;
this deliberately prevents unfinished proof candidates from entering the
existing minimal conditional import closure. Future callers can import the
facade and replace the explicit WX06 record by the constructed one.

See the [folder index](../README.md) and [assembly register](../ASSEMBLY.md).

Standalone prepared work-check:
package Irrationality-operator;
target +FRONTDOOR_SPECIALISATION_1.WX_FRONTDOOR_FINITE_BLOCK_DOMINANCE.WorkCheck_uncompiled:leanArts.
No worker assigned, request submitted, compilation, or final verification claimed.
