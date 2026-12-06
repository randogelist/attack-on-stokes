# Native weighted-kernel proof and sharp-AHVRPNT bridge edges

Branch: `main`. Target: soft A-Tier, with independent standard-axiom bridge checks.
Kernel r2 status: **native and compatibility work checks passed at source246;
subsequent transfer-integrability changes require their own fresh result**.
Prepared from verified project-receiver source
`8323dcc38c842d13876be6f601099d4c5e0164d6`.

## 1. Complete analytic boundary replaced

For an arbitrary measure space, an integrable nonnegative weight w and an
almost-everywhere nonnegative kernel q bounded by rho give integrable moments
q^n*w and the bound integral(q^n*w) <= rho^n*integral(w).
Strict positivity of q and w almost everywhere on a space with positive mass
makes every moment positive. `WeightedKernel.lean` proves these statements
using domination, integral monotonicity and support positivity; it introduces
no project axiom and imports no HVR provider.

`BeukersKernel.lean` identifies the literal cube kernel and weight:

    D(x,y,z) = 1 - (1-y*z)*x
    w = 1/D
    q = y*(1-y)*z*(1-z)*x*(1-x)/D.

The cube has positive measure, w and q are positive there, and q <= 1/24.
The base-weight mass is exactly 2*zetaThree. Its finiteness is proved first,
using only the retained lower-level JENN_eq_triple(0,0) and J_ENN_rr(0)
identities. No old higher-moment upper bound or integrability proof is used
as input to that calculation. The generic moment theorem then supplies all
higher-moment integrability, positivity and geometric decay.

Four public Beukers theorem statements remain unchanged while their proof
bodies use these native endpoints:

| Preserved theorem | Native provider |
| --- | --- |
| JJENN_upper | BeukersKernel.lintegral_moment_upper |
| integrableOn_JJ' | BeukersKernel.integrable_moment |
| JJ_pos | Retained transfer JJ_eq_form, then BeukersKernel.moment_pos |
| JJ_upper | Retained transfer JJ_eq_form, then BeukersKernel.moment_upper |

The polynomial/integer-form construction and integral transfer remain retained
source proofs. Every other Basic declaration body and every public signature
are preserved. The new kernel module imports Integral and Bound, never Basic,
so the dependency ordering is acyclic.

## 2. Share the actual arithmetic object

The literal `LanglandsAssembly.AHVRPNTSharpCutoff.twistCoeff` definition now
lives once in `LanglandsAssembly.AHVRArithmeticInput`. Both the raw arithmetic
consumer and the original sharp-reconstruction source import that thin module.
Its global name and body are unchanged. The other four raw arithmetic
definitions and the selected raw AHVRPNT axiom type are unchanged.

The zeta package adds a local `LanglandsAssembly` dependency alongside its
existing `IrrationalityOperator` dependency. The nine original Git dependency
entries, Lean 4.33.0, and Mathlib db584cd6d46c92f209a44c0f1c829460d327499d
remain unchanged. The raw selected spine imports only the thin shared arithmetic
module from Langlands; its existing no-donor environment gate remains required.

## 3. First literal sharp-input bridge

`SharpLocalL1.correctedLocalL1Bound_of_sharpReconstruction` composes the existing
project theorems AHVRPNT_TO_LOCAL_L1_BOUNDEDNESS_NATIVE_DUALITY and
MOVING_BASE_RESPONSE_L1_BOUND. It proves, from explicit SharpReconstruction chi,
uniform local L1 bounds for the real part of the actual corrected prime sum
at the moving response point. The proof uses the exact identity

    correctedReal = cutoff-one completion response - approximate response

and the triangle inequality for the actual restricted integrals. The native
work check rejects any transitive axiom beyond propext, Classical.choice and
Quot.sound. The standing sharp axiom is not invoked.

This edge has an independent check target. Its first assigned check reached
the native duality provider, then failed in an older transitive dependency.
The full sharp-to-zeta source assembly is now prepared in SHARP_NATIVE.md;
a matching successful native result is still required. The current three closed raw-input
endpoints are unchanged. The legacy NativeEndpoints and SharpAHVRPNT donor files now forward to their
original native project modules. Their former public declarations match those
providers, so both copied declaration sets are removed. The independent sharp
check jointly imports the legacy raw arithmetic and donor paths as well as the
new literal sharp bridge, explicitly checking that these paths can coexist.

## 4. Finite arithmetic certificate for the sharp route

`WeightedPrefix.weighted_sum_lower_of_prefix_lower` proves the finite Abel
comparison for nonnegative coefficients and decreasing nonnegative weights
normalized by w(1)<=1. If all prefixes A_n are at least c*n for N<=n<=X,
then the weighted sum S_X is at least c*U_X-c*N, with U_X the weight sum.

`WeightedPrefix.exists_prefix_lt_of_weighted_upper` combines an upper bound
eta*S_X<=U_X+E with the strict gap
E+eta*c*N < (eta*c-1)*U_X to produce a literal index n in [N,X] with A_n<c*n.
This is a finite theorem, not an ordinary PNT invocation or an axiom.

`ShrinkingWindow.lean` additionally proves the exact restricted-integral
averaging inequality A<=W+B/(2*a) on a symmetric window, and the finite cosine
lower bound with coefficient 1-delta. Both are actual proof bodies with explicit
integrability/nonnegativity hypotheses. The literal complex-power readout,
phase/main-term estimates, moving-sigma bounds and final cofinal assembly
are now attached in the prepared SharpCofinal route, pending native verification.

The remaining analytic connection and exact cutoff choices are recorded in
[SHARP_COFINAL_PLAN.md](SHARP_COFINAL_PLAN.md). Neither the L1 edge nor the
finite certificate is silently treated as that missing connection.

## 5. Assigned checks

All requests use package attack-on-zeta and the assigned native worker leaner-e-08.

| Planned request | Target | Gate |
| --- | --- | --- |
| zeta3-native-kernel-20261206-e08-r1 | +OddZetaConditional.Zeta3Native.NativeWorkCheck:leanArts | Kernel endpoints, complete raw-input zeta theorem, original exclusions/axioms |
| zeta3-native-kernel-compat-20261206-e08-r1 | +OddZetaConditional.Zeta3Native.ArithmeticCompatibilityWorkCheck:leanArts | Legacy and literal-object compatibility |
| zeta3-sharp-l1-20261206-e08-r1 | +OddZetaConditional.Zeta3Native.SharpLocalL1WorkCheck:leanArts | Literal corrected L1 bridge; standard axioms only |
| zeta3-weighted-prefix-20261206-e08-r1 | +OddZetaConditional.Zeta3Native.WeightedPrefixWorkCheck:leanArts | Finite prefix certificate; standard axioms only |
| zeta3-shrinking-window-20261206-e08-r1 | +OddZetaConditional.Zeta3Native.ShrinkingWindowWorkCheck:leanArts | Actual local-L1 averaging and finite cosine estimate; standard axioms only |

Prepared code is not a verified proof. A matching native terminal event and
actual completion of the corresponding gate are required for each result.
All compiler execution remains on the assigned E: worker. No local Lean,
Lake or kernel execution was used. Work passes, final certification and
historical-provider closure remain distinct.

## 6. First observed failures and next complete check

Source `531d913619eef4a8a7abef9071a4a60cfa3d23b1` was submitted at Test
`3d72ff3141b7f796b6e800824cfc96ed7cd462ae`, run `47695416659`.
Observed failures are retained in immutable request-specific evidence records.
The fixes are an explicit support predicate equality in WeightedKernel,
explicit IntegrableOn/finite-measure normalization in ShrinkingWindow,
two specific finite-sum imports in WeightedPrefix, and the current primitive
inverse-character API in the native GRH-core dependency. Statements remain
unchanged. No pass is inferred from individual dependency builds.

The next kernel requests use r2 identifiers. The complete sharp route is
checked by `zeta3-sharp-full-20261206-e08-r1`, whose
`SharpSoftAWorkCheck` includes all independent producer gates and the complete
cofinal/irrationality assembly. See SHARP_NATIVE.md for exact interfaces,
constants, input assumptions and the remaining historical-provider boundary.

## 7. Kernel r2 native result

Both kernel-r2 requests at source `246379355f0059a0a0eb70da4a0f34bb32faec7c`
finished with build exit 0 in run `47696950955`, jobs `146232066285` and
`146232066337`. The native gate printed the standard-only kernel and source
axioms and the exact selected raw soft-A axiom in the closed endpoints.
The following NATIVE_TRANSFER.md cut changes three more integrability bodies
and requires fresh verification. The separate full sharp r1 target failed;
its own record prevents conflating these successful raw checks with sharp closure.
