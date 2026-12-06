# Progressive ζ(3) framework spine

Date: 2026-12-06. Branch: main.
Scope: preserve the original unconditional theorem, then replace its providers
in small, independently reviewable steps.

## Selected workflow: two stages

1. **Project nativisation:** identify and cut the original edges; select exact
   native project endpoints as axiomatic inputs, with their receiving types fixed.
2. **Bridge reassembly:** derive the arithmetic, normalization and
   reidentification bridges that connect those inputs to the actual theorem.

The process and edge inventory are fixed in [NATIVE_WORKFLOW.md](NATIVE_WORKFLOW.md).
The first quantitative native cut is prepared in
[NativeArithmetic.lean](../OddZetaConditional/Zeta3Framework/NativeArithmetic.lean).
Its denominator and final arithmetic reassembly are now completely derived
at B-Tier in
[DENOMINATOR_REASSEMBLY_B_TIER.md](bridges/DENOMINATOR_REASSEMBLY_B_TIER.md).
The earlier implementation milestones below are replacement passes within
this two-stage process.

## Current concrete state

The original source is published at
[3226f2a9e0e91fdad4a62f0b88f0a75675549361](https://github.com/randogelist/attack-on-stokes/commit/3226f2a9e0e91fdad4a62f0b88f0a75675549361),
under `attack-on-zeta/zeta3-original`. It retains the upstream proof and
recovered `Zeta3Anchor.Certified` wrapper without adding an AHVR premise.

Its assigned native request is
[zeta3-original-20261206-e08-r1](https://github.com/randogelist/test/blob/8597d649ca5aa59a088bf9637be9faf0b62ceaf4/requests/zeta3-original-20261206-e08-r1.json),
bound to `leaner-e-08` and `+Zeta3Original.WorkCheck:leanArts`.
Publication is acknowledged. No native state or exit result was observed in
this work batch. The request does not test the new framework selector.

The selector in
[`OddZetaConditional/Zeta3Framework/Inputs.lean`](../OddZetaConditional/Zeta3Framework/Inputs.lean)
selects the existing project inputs as explicit axiomatic providers. The first
native edge cut adds one registered principal raw-estimate axiom, specialized
from the full AHVR provider under its standing input. The denominator bridges
are derived at B-Tier and await Lean encoding; they are not admitted as axioms.

## Invariants

1. Preserve `Zeta3Anchor.ZETA3_IRRATIONAL`,
   `Zeta3Original.ORIGINAL_ZETA3_IRRATIONAL`, and the upstream
   `zeta_3_irratoinal`. Their original proof remains available.
2. Keep the baseline on Lean 4.18 and its original Mathlib/PNT revisions.
   The existing AHVR framework package uses Lean 4.33 and Mathlib
   `db584cd6d46c92f209a44c0f1c829460d327499d`.
   A composed alternative must be checked in one compatible environment.
3. Give every alternative its own endpoint and explicit receiving hypotheses.
   Specializing to a selected project axiom records that dependency.
4. Remove a classical proof component only after an exact replacement provider
   is connected to its receiving theorem. A source rename or imported abstract
   structure is not an identification theorem.
5. The final integer-gap argument stays. Every construction must supply actual
   integer coefficients, nonzero forms, and sufficiently small values at the
   same unbounded indices.
6. Source preparation, native work acceptance, final certification, database
   admission, and published binary evidence remain distinct.

## The first interchange: replace the denominator provider

Write

```text
d_n = lcm(1,...,n)
Z   = sum_{m>=1} 1/m^3
L_n = d_n^3 * JJ(n)
```

The original proof already supplies the exact receiving data:

| Retained declaration | Mathematical content |
| --- | --- |
| `linear_int n` | `L_n = B_n + A_n * Z`, with integer coefficients |
| `fin_d_neq_zero n` | `d_n > 0` |
| `JJ_pos n` | `JJ(n) > 0` |
| `JJ_upper n` | `JJ(n) <= 2 * Z * 24^(-n)` |

The PNT-specific tail in the original `Basic.lean` begins at
`ε_N_def_of_pi_alt`, which invokes `pi_alt`. It is followed by
`eventuallyN_of_le`, the bound `d_n^3 <= 21^n`, and
`fun1_tendsto_zero`.

The new minimal receiving condition is:

```lean
def CofinalLCMCubeBound21 : Prop :=
  ∀ N : ℕ, ∃ n : ℕ,
    N ≤ n ∧
      (d (Finset.Icc 1 n) : ℝ)^3 ≤ (21 : ℝ)^n
```

This is a proposed interface, not a declaration already compiled in this
package. It is weaker than an eventual bound at every index.

At a good index, positivity and the retained geometric bound yield

```text
0 < L_n <= 2 * Z * (21/24)^n = 2 * Z * (7/8)^n.
```

For any positive epsilon, first choose a geometric-decay threshold N, then
use the cofinal bound at that N. This produces a positive integer linear
form smaller than epsilon. It avoids an all-index limit theorem and avoids
intersecting unrelated cofinal sets.

The recovered `ArithmeticCriterion.lean` already contains
`IRRATIONAL_OF_INTEGER_LINEAR_FORMS` and
`NO_POSITIVE_SMALL_INTEGER_MULTIPLES`, with proof bodies. The latter can use
`L := fun1` and the denominator of a hypothetical rational Z directly;
there is no need to choose a uniform pair of coefficient sequences.
Its port and exact native check belong to the receiving-kernel work.

### Provider A: use the stronger full AHVR arithmetic output

This is the preferred mathematical route when maximizing use of the existing
strong framework result:

```text
literal full AHVR
  -> rawCharacterEstimate_of_importedFormula, principal character
  -> log d_n = psi(n)
  -> eventual d_n^3 <= 21^n
  -> CofinalLCMCubeBound21
```

The historical theorem has the explicit input
`AHVR.ArithmeticHilbertVectorResolvent` and output
`AHVR.PrimeReconstruction.RawCharacterEstimate χ`.
It is source-pinned to
[AHVRPNT@03d04eadf1a3f54943ee2020a54492f552deaab7](https://github.com/randogelist/AHVRPNT/blob/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeTruncatedImport.lean).
For the principal character the required output is

```text
|psi(x) - x| <= C * (L + log x)^2 * sqrt(x).
```

Choose `eta > 0` with `3*(1+eta) < log 21`. Once
`C*(L+log n)^2/sqrt(n) <= eta`, the elementary LCM identity gives
`3*log d_n <= 3*(1+eta)*n < n*log 21`.
No ordinary PNT theorem or prime-counting asymptotic is needed as an
intermediate target.

The full AHVR source is recorded in the parent axiom register. Stage 1 now
extracts its principal raw-estimate output as a native axiomatic edge with
literal arithmetic definitions; the provider proof closure stays behind the
interface. The existing abstract `LanglandsAssembly.PrincipalAHVR` is a different type and cannot
stand in for this literal full-character input.

The literal principal-character identification, elementary `logLCM = psi`
identity and final quantitative adapter are derived in the new B-Tier bridge
note. Their Lean implementations remain pending. The historical raw-estimate
theorem is not a new unconditional proof claim.

### Provider B: use only literal sharp AHVRPNT

The existing sharp donor already contains the literal corrected prime sums,
completion correction, and critical-line zero multiplicities. Its standing
input is

```lean
LanglandsAssembly.AHVRPNTSharpCutoff.ahvrpntUnconditional
```

The minimal alternative derivation uses only the modulus-one character and
one fixed compact test:

```text
f(t) = (1 - |t|)_+^2
h(v) = 4*(v - sin v)/v^3, h(0) = 2/3.
```

The positive, eventually decreasing transform and a discrete Abel argument
give cofinal `psi(n) < c*n` for every `c > 1`. Set
`c = log(21)/3 > 1`, then use `log d_n = psi(n)`.

This route skips the quantitative raw estimate, RH/GRH, and ordinary PNT.
It is the previous B-Tier derivation awaiting formalization. Fixed-test
convergence is used only for that fixed test; no growing test family or
uniform convergence is inferred.

Both providers discharge the same receiving contract. Prove the generic
receiver once, then compare the dependency closures of the two alternatives.

The detailed quantitative and fixed-test derivations are preserved in
[research/AHVR_ZETA3_MINIMAL_RATIONAL_SPINE_B_TIER.md](research/AHVR_ZETA3_MINIMAL_RATIONAL_SPINE_B_TIER.md),
section 2. That report also supplies the later rational-function option.

## Replacement passes within the two-stage workflow

| Pass | Concrete work | Classical material removed from the alternative | Exit condition |
| --- | --- | --- | --- |
| P0 — original | Preserve source, wrapper, exact lock and target-specific audit; submit worker 08 | None | Matching native result for the immutable baseline request |
| P1 — PNT interchange | Port the retained receiving core into the framework environment; connect Provider A or B to `CofinalLCMCubeBound21` | `pi_alt`, prime-counting asymptotics, original denominator-growth tail, all-index convergence tail | Native-checked alternative with explicit AHVR input and no use of original irrationality as its proof |
| P2 — import separation | Put the retained geometry/arithmetic in a parallel namespace and PNT-free import closure | PNT package from alternative imports | One compatible environment, no duplicate global declarations, baseline still unchanged |
| P3 — rational construction | Use finite Euler/moment identities, rational kernels, partial fractions and telescoping to provide exact integer forms | Legendre/double/triple-integral construction where the new provider is complete | Exact equality with actual Z, clearing, nonzero and decay all connected to the same receiver |
| P4 — AHVR spectral readout | Identify literal zero measures; extend Poisson calculus to the chosen weighted kernels; prove the affine ζ3 identity | More of the classical analytic construction | Exact weighted spectral-to-arithmetic identity with all normalization constants |
| P5 — accelerated family | Construct an infinite spectral/rational filter family with an integer clearing factor and sufficiently small nonzero values | Remaining classical smallness provider | A cofinal family satisfying the integer-gap contract |
| P6 — composition | Specialize explicit receiving theorems to the selected project axiom inputs | Only the components actually replaced above | Native check of the composed alternative and exact axiom dependency record |

P1 and P2 are logically separate milestones: referencing only the pre-PNT
lemmas of `Basic` can avoid PNT in the new proof term while still importing
PNT into the environment. The clean alternative must address both.
Do not copy the global declarations from `Basic` and then co-import both
copies. A parallel namespace in the new compatible core preserves the
untouched baseline.

## What to reuse from the rest of the project

The selector exposes principal AHVR, abstract principal AHVRPNT, HVR positive
resolvent, HVR Bernstein growth, QQRH, and literal sharp AHVRPNT. Their exact
roles and identification obligations are in [INPUTS.md](INPUTS.md).

Existing finite algebra can save work at P3:
`Zeta3EulerMomentBridge` has `moment_euler`,
`moment_euler_iterate`, `cubic_resolvent`,
`cubic_resolvent_unique`, and annihilator identities.
These are candidates for the Euler filter and cubic reciprocal-moment
arithmetic. Their specific polynomial moment functional must be identified
with the selected ζ3 construction.

`Zeta3AnchoredArithmeticBridge` supplies explicit anchored-error identities,
weight identities and local integrality conditional on residual information.
Use it where its exact hypotheses match. A local residual lemma or finite
certificate does not supply a global exponentially shrinking family.

HVR positivity, Gram/determinant identities, and resolvent calculus can replace
analytic steps after the actual measure, kernel and moment identifications
are proved. Bernstein growth for an abstract variation sequence gives no
uniform filter estimate until that sequence is identified with the one used.

The previously derived rational-function route remains an intermediate option:
a rational product, squared kernel, differentiated series, partial fractions,
and a telescoping recurrence can produce a complete classical small-form
provider without the original integral geometry. AHVR then still supplies
the denominator bound. That route reduces classical geometry; it does not
by itself move the smallness proof into AHVR.

## Maximum AHVR contribution: exact endpoint and remaining gap

The stronger research target is a prime-erasing spectral readout whose
gamma-side expression is rational plus an integer multiple of ζ3.
The detailed earlier derivation is preserved in
[research/AHVR_ZETA3_MAXIMAL_CONTRIBUTION_B_TIER.md](research/AHVR_ZETA3_MAXIMAL_CONTRIBUTION_B_TIER.md).

One all-character design, for an odd prime q, uses a polynomial
`B in r^4*(1-r)^4*Z[r]` and

```text
theta = r*d/dr
W = (theta+1)^3*(theta+2)^3 B
J(W) = sum_n c_n * H_n^(3),  W(r)=sum_n c_n*r^n.
```

The proposed exact readout is

```text
pi/(q*(q-1)) * nu_sum_q(f_W) = J(W) - W(1)*Z.
```

The special Euler factors eliminate the two extra rational correction sums.
If the degree is N, `d_N^3` clears the rational coefficients without an
additional conductor denominator. Character orthogonality shifts the first
surviving prime frequency; the test support then erases the prime side.

This gives a finite exact arithmetic readout, not yet an irrationality
certificate. The remaining target is a cofinal family with

```text
0 < | d_N^3 * (J(W_N) - W_N(1)*Z) | -> 0.
```

The nonzero condition concerns the actual value, not just `W_N(1) != 0`.
A valid sign argument, or a separately proved absolute-value criterion, must
connect it to the final integer-gap contradiction.

The previous analysis found that simple weighted sup-norm control gives
only polynomial improvement in degree, while `d_N^3` has exponential
scale. Increasing the conductor alone does not close that gap; signed
spectral cancellation or a genuinely accelerated family is still required.
Those are open construction obligations, not extra project axioms added by
this plan.

## Immediate implementation order

1. Retain the native baseline result when it is available for its exact
   request. Missing Lean 4.18 or matching compiled imports is an infrastructure
   obstruction; preserve the candidate and the request history.
2. In the 4.33 framework environment, prepare the generic arithmetic receiver
   and the explicit PNT-free Beukers core. Porting is a separate native check.
3. Use the extracted principal quantitative endpoint as the Stage 1 input;
   formalize the derived denominator bridge in Stage 2. The literal sharp
   donor supplies the weaker fixed-test alternative.
4. Connect an explicitly parameterized AHVR irrationality alternative. Record
   the assumptions in its own audit. Keep the original result available.
5. Replace the small-form provider incrementally through P3–P5, with exact
   arithmetic and asymptotic gates at each stage.

The completed work of this batch is source preservation, immutable submission,
input selection, the first native quantitative edge cut, and a complete
B-Tier denominator reassembly. The Lean bridge and spectral acceleration
construction remain outstanding.
