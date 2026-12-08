# AX05 native closure — native work evidence

Status: NATIVE_WORK_PASS / AX05_NATIVE_CLOSED at the exact source revision below.
This is not final certification, database admission, or a published theorem-binary.
Base: `4832063afad10712d17df3f38d05809f0b6e5b85`.
Frozen target: `NumberTheory.FrontdoorSpecialisation2.ax05_native :
AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE`.

Both explicit sub-axioms have compiled theorem bodies at the recorded revision:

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
adoption or certification. The original candidate has now passed the exact native work check.

## Immutable native work evidence (2026-12-08 UTC)

| Stage | Source revision | Request | Run / job | Worker | Exit |
| --- | --- | --- | --- | --- | --- | --- |
| Conditional subspine | `541a8edcc04697d94c9a8b39d9c6fb1e0095249c` | `fdsp2-ax05-subspine-541a8ed-e05-r4` | [48155541803 / 147793904842](https://github.com/randogelist/test/actions/runs/48155541803/job/147793904842) | Leaner-05 | 0 |
| Full AX05 | `541a8edcc04697d94c9a8b39d9c6fb1e0095249c` | `fdsp2-ax05-native-541a8ed-e05-r2` | [48156217851 / 147796307749](https://github.com/randogelist/test/actions/runs/48156217851/job/147796307749) | Leaner-05 | 0 |

Full AX05 build finished at 20:40:22 UTC, phase `build`, 2597 jobs.
Both `NativeEndpoint_uncompiled` and `NativeMain_uncompiled` were built.
No explicit research premise remains in the endpoint type.
A separate transitive axiom audit was not performed.

## Receiver handoff

The public source facade `SUB_PACKAGE_MAIN` imports the compatibility endpoint,
which imports the native endpoint. FDSP2 can supply `ax05_native` in place
of its explicit AX05 argument. No FDSP2 main assembly edit was made.
The receipt above verifies the isolated native root, not the public facade
as a separately selected build target. Historical `_uncompiled` filenames
are retained to preserve imports and exact evidence binding.

