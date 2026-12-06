# Native zeta-three assembly

Current verified proof source: **`8165544d90638002991e22f137e5bada1bf8d7d9`**.
Both complete native routes passed on `leaner-e-08`, with their separate
one-input soft-A axiom boundaries. Documentation/evidence publication is
separate from that exact compiled source; no final certification is claimed.
Target: A-Tier, soft, with separate raw-estimate and native sharp-reconstruction inputs.
Package: `attack-on-zeta`, Lean `4.33.0`, Mathlib
`db584cd6d46c92f209a44c0f1c829460d327499d`.

Complete native targets:

```text
+OddZetaConditional.Zeta3Native.NativeArithmeticWorkCheck:leanArts
+OddZetaConditional.Zeta3Native.SharpSoftAWorkCheck:leanArts
```

The assigned worker is `leaner-e-08`. A source publication or a submission
does not establish queue state, a compiler pass, or final certification.

The [historical-input inspection](AHVRPNT_PROVENANCE.md) identifies that raw
estimate as a genuine historical AHVRPNT proof component. Its conditional
provider has an explicit AHVR premise. The raw selector assumes the
component's conclusion and is not the historical sharp-reconstruction
capstone's exact statement or a native application of that theorem.

## Current result: both native routes passed after the arithmetic cuts

Both complete targets passed at source
`8165544d90638002991e22f137e5bada1bf8d7d9`, under Test request commit
`dcd9eb5eef9970e12a6ec2bc01b6ee24a862cbbd`, run `47703997727`.

| Request | Native job | Terminal result |
| --- | --- | --- |
| `zeta3-native-arithmetic-20261206-e08-r2` | [146254276305](https://github.com/randogelist/test/actions/runs/47703997727/job/146254276305) | Build exit 0 at `2026-12-06T21:29:42.387603+00:00`. |
| `zeta3-sharp-arithmetic-20261206-e08-r2` | [146254276320](https://github.com/randogelist/test/actions/runs/47703997727/job/146254276320) | Build exit 0 at `2026-12-06T21:32:38.892431+00:00`. |

The native arithmetic target includes the complete raw route, all earlier
finite/receiver/kernel gates, the Hasse coefficient gate, and the new
transitive proof-dependency gate. It recorded fresh builds of the integer
Rodrigues producer, Legendre polynomial, Basic, receiver and all new check
modules, then completed all eight markers. Its 40 printed axiom lists contain
only the standard three for the checked bridge theorems; each closed raw
endpoint has exactly `Zeta3Native.SoftA.AHVRPNT` in addition.

The sharp target freshly rebuilt its cofinal assembly, closed endpoints and
complete check modules. All five final markers completed. Its 40 printed
axiom lists contain only the standard three for the core bridges; each closed
sharp endpoint has exactly the existing
`LanglandsAssembly.AHVRPNTSharpCutoff.ahvrpntUnconditional` axiom in addition.
The raw-input axiom and incidental GRH core were excluded from the sharp
environment. The raw and sharp inputs are separate alternatives, not a
conjunction required by one endpoint.

Exact records: [native arithmetic pass](evidence/zeta3-native-arithmetic-20261206-e08-r2.json)
and [sharp arithmetic pass](evidence/zeta3-sharp-arithmetic-20261206-e08-r2.json).
The first complete sharp pass at source `c5d486b73fce46949df708ea075482508e9b2119`
and all intervening failures remain immutable history.

### What has been nativized

| Boundary | Verified native construction |
| --- | --- |
| Sharp AHVRPNT to arithmetic growth | Native duality and completion bounds, literal cosine formula, shrinking-window averaging, finite weighted-prefix contradiction, and cofinal Mangoldt/LCM control. No ordinary PNT endpoint is needed. |
| Integer discreteness | The actual project `IrrationalityOperator.Intermediate.E01_integer_form_soundness` receiver. |
| Beukers analytic estimates | Seven weighted-kernel/integrability replacements plus three fixed-slice compact-continuity replacements: ten public proof bodies in total. |
| Integer polynomial coefficients | The actual integer Hasse derivative, mapped and identified with the original Rodrigues normalization. |
| Monomial denominator clearing | Direct interval-membership divisibility into the actual finite LCM and its powers. |

The worker inspected transitive type/value dependencies of both
`Zeta3Native.beukersEndpoints` and the explicit native raw receiver. It
confirmed that neither proof depends on `shiftedLegendre_eq_sum`,
`Finsum_iterate_deriv`, `d_sq'`, `d_cube'` or `d_pow`. Those old declarations
remain available for compatibility. Missing declarations and extra axioms
would have failed the gate.

The current Basic source is 678 lines, compared with 922 before the additional
transfer and fixed-slice cuts. Public statements are preserved. No new project
axiom was introduced by these replacements.

The [sharp proof spine](SHARP_NATIVE.md), [arithmetic cut record](NATIVE_ARITHMETIC.md),
[remaining native plan](NATIVE_NEXT.md), and [historical provenance boundary](AHVRPNT_PROVENANCE.md)
describe the result and its remaining obligations. The historical AHVR premise
and exact historical-provider application are not discharged by these passes.

## Verified native kernel and raw closure

Both kernel-r2 targets passed at source
`246379355f0059a0a0eb70da4a0f34bb32faec7c`, under Test request commit
`8c3c707e581fc3229e854de61f786ac26aec3325`.
The [native job](https://github.com/randogelist/test/actions/runs/47696950955/job/146232066285)
recorded fresh builds of WeightedKernel, BeukersKernel, the four initial Basic
proof replacements, the receiver and the full raw soft-A gate, with build exit 0.
All five completion markers were present. The kernel endpoints printed only
the standard three axioms, and the closed raw endpoints printed exactly those
plus `Zeta3Native.SoftA.AHVRPNT`. The original exclusions passed as well.
The [compatibility job](https://github.com/randogelist/test/actions/runs/47696950955/job/146232066337)
also built its actual check module and completed with exit 0. Its source-matching
axiom lists are in the native job; it printed only its compatibility marker.

These passes verify the first four kernel replacements and the shared native
arithmetic/donor import wiring. The subsequent three
transfer-integrability replacements were verified at source4a5 as recorded
above. These earlier passes do not verify the complete sharp route.

## Verified project receiver

The project E01 receiver attachment passed at source
`8323dcc38c842d13876be6f601099d4c5e0164d6`, under Test request commit
`4904eba3c2af10a8a6985c116e7cb9c6843f484f`.
The [native job](https://github.com/randogelist/test/actions/runs/47693557325/job/146221339760)
completed the receiver, finite and sole-AHVRPNT gates with actual build exit 0.
The [compatibility job](https://github.com/randogelist/test/actions/runs/47693557325/job/146221339729)
also completed with build exit 0. E01 and the attached receiver printed only
the three standard axioms; each closed endpoint retained exactly the selected
raw AHVRPNT axiom in addition. [PROJECT_RECEIVER.md](PROJECT_RECEIVER.md)
retains the exact evidence and coefficient adapter.

## Verified stage: finite arithmetic and an explicit AHVR envelope

Both finite-r2 targets passed at source
`a04b6f559381c01a39841190a220f21ed0e850f5`, under Test request commit
`47ab7e9af8bcb3f54b036232a15ff1d4b52dbb36`.
The [native job](https://github.com/randogelist/test/actions/runs/47692482095/job/146217935529)
and [compatibility job](https://github.com/randogelist/test/actions/runs/47692482095/job/146217935456)
record actual builds, terminal exit 0, and their completion markers.

The selected proof defines the denominator by a finite LCM and its arithmetic
statistic by the literal Mangoldt sum. Its finite `log denominator = psi`
identity and explicit cubic-Taylor AHVR envelope passed the standard-axiom
gate. The sufficient cutoff is `exp(max 1 (max L (192*C/epsilon)))`.
The base-21 margin uses `exp(1) <= 11/4`. The native gate also confirmed the
absence of the excluded prime-counting, Chebyshev, and legacy-provider
declarations from the selected environment.

The compatibility job completed the sole-AHVRPNT audit: each closed endpoint
retained exactly `Zeta3Native.SoftA.AHVRPNT` in addition to the three standard
axioms. The finite-r1 error and one-line r2 repair are retained as history in
[FINITE_NATIVE.md](FINITE_NATIVE.md). Exact successful bindings are in
[native r2 evidence](evidence/zeta3-native-finite-20261206-e08-r2.json) and
[compatibility r2 evidence](evidence/zeta3-native-finite-compat-20261206-e08-r2.json).

## Earlier stage: cofinal receiver and isolated raw arithmetic

The [nativisation record](NATIVISATION.md) describes the new selected path.
`SoftA` now imports `NativeAHVR`, which attaches a cofinal denominator receiver
to the retained Beukers theorem bodies. Its arithmetic input definitions are
isolated from the sharp donor and legacy standing axioms. The selected path
does not import the mixed StrongPNT/AHVR `Spine` or `StrongPNTEnvelope`.

The receiver accepts `d_n^3 <= a^n` at arbitrarily large natural indices for
any real `0 <= a < 24`. AHVR still supplies the convenient base-21 instance.
The Beukers source also uses ordinary p-series convergence in place of its
special-zeta-value detour, and each former full `Mathlib.Tactic` import in the
selected project modules is replaced by specific tactic imports.

`NativeWorkCheck` includes the existing sole-axiom gate and adds checks of the
new receiver, AHVR adapters, and absence of the removed project declarations.
That stage passed at `86ffad368e3ffca6ed3691da3e60e3766d86eb46` under
`zeta3-nativisation-20261206-e08-r1` on worker08. Its
[matching native job](https://github.com/randogelist/test/actions/runs/47688923010/job/146206773782)
finished with build exit 0 and the native-receiver completion marker. The new
cofinal receiver and raw-estimate adapter printed only `propext`,
`Classical.choice`, and `Quot.sound` as transitive axioms.

A separate worker08 request, `zeta3-arithmetic-compat-20261206-e08-r1`, checks
the two modified legacy compatibility modules alongside the shared definitions.
Those modules remain outside the selected `NativeWorkCheck` import path.
Both immutable requests were published at Test commit
`ed2ca815a4b7dee09d51653b907a81be0415874d`. The
[matching compatibility job](https://github.com/randogelist/test/actions/runs/47688923010/job/146206773795)
also finished with build exit 0 and completed the sole-AHVRPNT gate. The three
closed endpoints retained exactly `Zeta3Native.SoftA.AHVRPNT` in addition to
the three standard axioms. The two exact result bindings are recorded in
[native evidence](evidence/zeta3-nativisation-20261206-e08-r1.json) and
[compatibility evidence](evidence/zeta3-arithmetic-compat-20261206-e08-r1.json).
This verifies the first nativisation source; it does not verify the later
finite-native revision or its repair.

## Next project endpoint

[NEXT_NATIVE_RECEIVER.md](NEXT_NATIVE_RECEIVER.md) specifies the next separate
replacement: adapt the existing integer-form witnesses to the project's proved
`IrrationalityOperator.Intermediate.E01_integer_form_soundness`. The
adapter and package wiring have matching worker results recorded in
[PROJECT_RECEIVER.md](PROJECT_RECEIVER.md).

## Historical source-cut work record

Request `zeta3-native-cutouts-20261206-e08-r1` compiled source
`66669e703b683bfebab41124bcb7e2404033c9e9` on `leaner-e-08` and finished
with compiler exit code 1. Its [matching native log](https://github.com/randogelist/test/actions/runs/47678092163/job/146172528997)
reported four elaboration errors in `StrongPNTEnvelope.lean` and
`AHVREnvelope.lean`. The retained Beukers cutout, LCM arithmetic, integer-form
receiver, and existing framework arithmetic module were recorded as built.
The downstream combined target was not reached successfully.

The r2 revision corrected the root namespace of the logarithm little-o theorem,
explicitly unfolded the exponential-limit composition, and normalized addition
order in both one-sided psi bounds. Its request
`zeta3-native-cutouts-20261206-e08-r2`, bound to source
`d876883f344b510d8e5ec44d77bbee0274438ef3`, built both repaired envelopes and
`Spine.lean` on worker08. The [matching native log](https://github.com/randogelist/test/actions/runs/47678980089/job/146175375407)
then reported one unsolved complex-norm/real-absolute-value equality in
`AHVRLiteralBridge.lean`; the overall build again finished with exit code 1.

The r3 revision replaced that broad simplification with the explicit norm
identity for the real embedding into the complex numbers. Its complete target
and axiom checks then passed, with compiler exit code 0. Exact bindings and
diagnostics are retained under `evidence/`, one immutable record per request.

## Selected soft A-Tier extension

The r3 request `zeta3-native-cutouts-20261206-e08-r3` passed the complete native
work target at source `76db21f37cec9d956ef56be8023d1d095a488d85`, including
exact endpoint checks and the declared axiom allowlists. Its successful native
job is [here](https://github.com/randogelist/test/actions/runs/47679399375/job/146176750062),
with the immutable receipt under `evidence/`.

The [raw-estimate assembly](SOFT_A.md) attaches the retained Beukers proof
bodies and constructs `Zeta3Native.beukersEndpoints` as a theorem. Its selected
closed endpoint is `Zeta3Native.SoftA.ZETA3_IRRATIONAL`, whose only additional
project axiom is `Zeta3Native.SoftA.AHVRPNT`. Request
`zeta3-soft-ahvrpnt-20261206-e08-r4` passed its complete
`+OddZetaConditional.Zeta3Native.SoftAWorkCheck:leanArts` target at source
`9255d9ee1617c63af752e086184b21ecd7d38146`.
The [matching worker08 job](https://github.com/randogelist/test/actions/runs/47685018810/job/146194551039)
finished with build exit code 0 and completed the final endpoint and axiom
checks. The reconstructed Beukers theorem and parameterized implication use
only the three standard axioms; each closed endpoint additionally uses exactly
the selected AHVRPNT axiom. The exact receipt is
[`evidence/zeta3-soft-ahvrpnt-20261206-e08-r4.json`](evidence/zeta3-soft-ahvrpnt-20261206-e08-r4.json).

The historical source-cut assembly below remains available with its original,
explicitly broader axiom lists and its separate
`+OddZetaConditional.Zeta3Native.WorkCheck:leanArts` target.

## The assembled theorem

The parameterized receiver proves irrationality of the actual value

\[
\zeta_3=\sum_{n\ge0}\frac1{(n+1)^3}
=\Re\zeta(3)
\]

from the retained Beukers endpoints and either of two arithmetic inputs:

1. The recovered classical StrongPNT statement for the literal Chebyshev psi.
2. The principal square-root error bound supplied by the selected full-AHVR
   raw-character endpoint, after a proved finite arithmetic identification.

The original Lean4.18 theorem and its complete preserved source package remain
at `../zeta3-original/`. That package does not import this native assembly.

## Historical Stage 1: the source endpoints are explicit

This table describes the earlier `ProjectInputs` wrappers. The selected
`SoftA` endpoint instead supplies the Beukers theorem bodies and uses the
single explicit `SoftA.AHVRPNT` axiom, as verified above.

| Source input | Exact role | Current native status |
| --- | --- | --- |
| `ProjectInputs.retainedBeukersSource` | Original integral identity, integer coefficients, strict positivity, and upper bound | Historical retained-source axiom; the selected `SoftA` assembly replaces it with the proved `beukersEndpoints` |
| `ProjectInputs.strongPNTSource` | `psi(x)-x = O(x exp(-c sqrt(log x)))` for some positive c | Exact theorem-statement cut from the historically ported donor; provider proof is not imported in this stage |
| `Zeta3Framework.NativeArithmetic.principalRawCharacterEstimate` | Full-AHVR principal arithmetic output | Existing authorized project input, reused without another normalization axiom |

Only the first two are new global axiom declarations in that earlier assembly.
The AHVR closure does **not** use `strongPNTSource` or the weak sharp
critical-line reconstruction axiom. Full AHVR and that weaker sharp statement
remain distinct inputs.

No axiom asserts irrationality, small integer forms, the LCM/psi identity,
the base-21 denominator estimate, or the final geometric contraction.

## Stage 2: connecting proofs are supplied

| File in `OddZetaConditional/Zeta3Native/` | Supplied proof or source cut |
| --- | --- |
| `BeukersCutout.lean` | Actual Rodrigues polynomial, original double/triple integrals, real zeta series, native LCM, exact source signatures, and integer-coefficient reordering |
| `StrongPNTEnvelope.lean` | Small envelope adapter extracted from Smoll-Reemanian, plus the eventual relative-error bound |
| `AHVRLiteralBridge.lean` | Principal twist equals von Mangoldt, finite psi-sum identification, and complex norm equals the real absolute error |
| `AHVREnvelope.lean` | Square-root error with a logarithmic square gives every positive eventual relative-error budget |
| `LCMArithmetic.lean` | Exact Mathlib `log(lcmUpto n) = psi(n)` endpoint and a general exponential budget theorem |
| `IntegerForms.lean` | Positive integer discreteness and the eventual geometric irrationality receiver |
| `Spine.lean` | Both arithmetic branches, the base-21 bound, the 7/8 contraction, and actual-zeta irrationality compositions |
| `ProjectInputs.lean` | The explicit source-axiom instances and optional closed wrappers |
| `WorkCheck.lean` | Exact-type examples and separate transitive axiom allowlists for the core and the two wrappers |

These native bridges passed the earlier source-cut target at its recorded r3
source. The attached Beukers proof bodies and sole-raw-estimate endpoint passed the
selected soft A-Tier target at its own recorded r4 source. Each result retains
its exact source and request binding.

## The arithmetic splice

Let `d_n = Nat.lcmUpto n`. The retained Mathlib identity is

\[
\log d_n=\psi(n).
\]

For `epsilon = log(21)/3 - 1 > 0`, either arithmetic input supplies

\[
\psi(n)\le(1+\epsilon)n=\frac{\log21}{3}n
\quad\text{eventually}.
\]

The native finite bridge then proves

\[
d_n^3\le21^n\quad\text{eventually}.
\]

This directly replaces the original `pi_alt -> epsilon bound ->
d_n <= n^(pi(n))` detour. The generic version of the new bridge proves

\[
a>0,\quad kc\le\log a,\quad\psi(n)\le cn
\quad\Longrightarrow\quad d_n^k\le a^n.
\]

The AHVR branch makes the arithmetic readout literal:

\[
\operatorname{psiError}(\mathbf1,x)
=\bigl(\psi(x)-x:\mathbb C\bigr).
\]

Thus its source estimate

\[
|\psi(x)-x|\le C(L+\log x)^2\sqrt{x}
\]

gives the needed relative budget directly, using
`(log x)^2 = o(sqrt x)`. No ordinary prime-counting theorem is introduced.

## Retained Beukers receiver

The integral and coefficient conventions are copied from the original source.
The retained inputs imply

\[
0<J_n\le 2\zeta_3\,24^{-n},
\qquad d_n^3J_n=A_n\zeta_3+B_n,
\qquad A_n,B_n\in\mathbb Z.
\]

Consequently the native assembly proves

\[
0<d_n^3J_n\le2\zeta_3(7/8)^n\longrightarrow0.
\]

If `zetaThree = p/q`, multiplication by the positive denominator `q` produces
a positive integer smaller than one. The receiver proves that contradiction
directly. Eventual bounds suffice; it imposes no new all-index bound.

## What was cut out

- The old external `PrimeNumberTheoremAnd.Consequences` import and its
  prime-counting conversion are not imported by the native receiver.
- The Smoll-Reemanian envelope no longer imports the shifted-Taylor/RH stack.
  Static inspection of its original file found a closure of 110 project
  modules; the extracted envelope imports seven Mathlib modules directly.
- No full AHVR, HVR, QQRH, or StrongPNT provider proof is rebuilt merely to
  select its endpoint. The literal existing AHVR input is connected by a
  proved finite arithmetic bridge.

This is project-level extraction. Mathlib arithmetic, integration, and
topology foundations are still retained; no Mathlib-independence claim is made.

## Historical sources and their scope

- Original proof:
  `ahhwuhu/zeta_3_irrational@e8785315a01c8fbcddaa0fc03b3c8b29a61bc1f1`.
  The preserved copy is at attack-on-stokes source
  `3226f2a9e0e91fdad4a62f0b88f0a75675549361`.
- StrongPNT source:
  `AlexKontorovich/PrimeNumberTheoremAnd@3853b4ba456ebf0d441e46c68df49231b5ec0d8a`.
  Its `ChebyshevPsi` abbreviation is exactly `Chebyshev.psi`.
- StrongPNT Lean4.33 port record:
  `randogelist/Methlib@7c4da834ee304fc68bd50979e7a980bfc9f25d57`,
  `STRONGPNTINTEGRATION/evidence/run-44975991066.json`.
  The recorded verified source is `b74c683221806dec9bf12824fcffe04da59fad76`.
  That historical result does not verify this new combined source.
- Envelope proof donor:
  `randogelist/Smoll-Reemanian@533fd6aa43370a55c1f0f66383267e1216a7d863`,
  `SmollReemanian/StrongPNTPrimeAbelEnvelope.lean`.
- Full-AHVR arithmetic definitions and raw-estimate source:
  `randogelist/AHVRPNT@03d04eadf1a3f54943ee2020a54492f552deaab7`,
  `project/src/AHVRPrimeMellin.lean`, `AHVRPrimeBoundary.lean`,
  and `AHVRPrimeTruncatedImport.lean`.

The original worker08 attempt `zeta3-original-20261206-e08-r1` ended at
preflight with missing `/opt/lean/toolchains/lean-4.18.0-linux/bin/lake`.
Its proof compilation never started. This new assembly uses the existing
Lean4.33 foundation and has a fresh request binding.

## Evidence boundary

The selected `SoftAWorkCheck` target passed on worker08 at source
`9255d9ee1617c63af752e086184b21ecd7d38146`. Its gate checks the attached
Beukers proof bodies and requires AHVRPNT to be the sole project axiom in all
three final endpoints. This is a soft A-Tier native work pass; final
certification, database admission, and binary publication are separate.
Updating these records does not establish a compiler result for a later commit.

The StrongPNT provider attachment remains an alternative route. It is not
required by the selected soft A-Tier AHVRPNT endpoint. A later fully
unconditional native theorem would additionally attach an accepted proof of
its arithmetic provider; that is separate from the current soft A-Tier goal.
