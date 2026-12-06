# Native zeta-three assembly

Status: **repaired source; replacement assigned-worker result pending**.
Target: A-Tier preparation, with explicit Stage 1 source inputs.
Package: `attack-on-zeta`, Lean `4.33.0`, Mathlib
`db584cd6d46c92f209a44c0f1c829460d327499d`.

Native target:

```text
+OddZetaConditional.Zeta3Native.WorkCheck:leanArts
```

The assigned worker is `leaner-e-08`. A source publication or a submission
does not establish queue state, a compiler pass, or final certification.

## Native work record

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

This revision replaces that broad simplification with the explicit norm identity
for the real embedding into the complex numbers. The endpoint statements and
source inputs are unchanged. The final combined target and its axiom checks
still require a successful assigned-worker result. Exact failed bindings and
diagnostics are retained under `evidence/`, one immutable record per request.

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

## Stage 1: the source endpoints are explicit

| Source input | Exact role | Current native status |
| --- | --- | --- |
| `ProjectInputs.retainedBeukersSource` | Original integral identity, integer coefficients, strict positivity, and upper bound | Explicit retained-source axiom; replay of the original analytic/integrality proofs is not yet attached |
| `ProjectInputs.strongPNTSource` | `psi(x)-x = O(x exp(-c sqrt(log x)))` for some positive c | Exact theorem-statement cut from the historically ported donor; provider proof is not imported in this stage |
| `Zeta3Framework.NativeArithmetic.principalRawCharacterEstimate` | Full-AHVR principal arithmetic output | Existing authorized project input, reused without another normalization axiom |

Only the first two are new global axiom declarations in this assembly.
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

The proofs are source candidates until the exact assigned-worker target passes.
No closure sign is associated with this source preparation.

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

## Remaining source attachment

1. Obtain the matching native work result for this assembly and fix any
   reported elaboration errors without changing theorem contracts.
2. Replace `retainedBeukersSource` by native replay of the source integrality,
   integral-transfer, positivity, and upper-bound proofs. The source interface
   has already fixed the actual integrals and polynomial convention.
3. For an unconditional StrongPNT-based replay, attach the already ported
   provider proof to `strongPNTSource` in the matching foundation.
4. For the selected framework route, replace the standing full-AHVR project
   input by its accepted native provider when its proof closure is attached.

The closed source wrappers are conditional on their displayed source axioms.
They do not turn this prepared assembly into a newly certified unconditional
proof of zeta-three irrationality.
