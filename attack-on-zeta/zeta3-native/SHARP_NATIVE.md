# Native sharp-AHVRPNT route to zeta-three irrationality

Branch: `main`. Target: soft A-Tier with standard-axiom bridge proofs.
Current verified source: **`8165544d90638002991e22f137e5bada1bf8d7d9`**.
The complete sharp route passed after the Hasse coefficient, fixed-slice and
finite-LCM replacements. Request `zeta3-sharp-arithmetic-20261206-e08-r2`,
run `47703997727`, job `146254276320` finished with native build exit 0 at
`2026-12-06T21:32:38.892431+00:00`. The core bridge declarations printed only
the standard three axioms; every closed endpoint printed exactly those plus
the existing sharp input axiom. All five final markers and both input/import
exclusion gates completed.
[Exact current evidence](evidence/zeta3-sharp-arithmetic-20261206-e08-r2.json)
contains the source/request binding, actual builds, terminal event and all
40 printed axiom lists.

The separate native arithmetic target passed on the same source, including
its Hasse and actual proof-dependency cut gates. See
[NATIVE_ARITHMETIC.md](NATIVE_ARITHMETIC.md).
The first complete sharp pass at source
`c5d486b73fce46949df708ea075482508e9b2119` remains in
[its original evidence record](evidence/zeta3-sharp-full-20261206-e08-r6.json).
These are native work passes; historical-provider closure and final
certification remain separate.

## The input boundary

The parameterized theorem assumes exactly

```lean
hSharp : LanglandsAssembly.AHVRPNTSharpCutoff.SharpReconstruction
  (1 : DirichletCharacter ℂ 1)
```

This is the actual native project's sharp-reconstruction proposition, with its
actual finite prime statistic, correction integral and moving response point.
It is not a predicate on a freely chosen replacement prime statistic. The
parameterized implication introduces no new project axiom and does not use a
raw-character estimate. Its transitive axiom gate permits only `propext`,
`Classical.choice` and `Quot.sound`.

The separate `SharpSoftA` endpoint applies the existing standing assumption
`LanglandsAssembly.AHVRPNTSharpCutoff.ahvrpntUnconditional` to the principal
character modulo one. That existing declaration is an axiom despite its name.
The closed sharp endpoint must retain exactly that project axiom in its audit.
The original raw-input `SoftA` endpoint remains a separate theorem with its
original `Zeta3Native.SoftA.AHVRPNT` axiom.

Neither route discharges the historical provider's explicit
`AHVR.ArithmeticHilbertVectorResolvent` hypothesis. Historical source identity
and receipt limitations remain recorded in `AHVRPNT_PROVENANCE.md`.

## The proof spine

Let `psi` be the native finite Mangoldt sum and let

\[
\sigma_X=\frac12+\frac1{\sqrt{\log X}},\qquad
w_n=n^{-\sigma_X},\qquad
U_X=\sum_{n=1}^{X}w_n,\qquad
S_X=\sum_{n=1}^{X}\Lambda(n)w_n.
\]

### 1. Use the existing native analytic theorem

`AHVRPNT_TO_LOCAL_L1_BOUNDEDNESS_NATIVE_DUALITY` supplies the native response
bound from explicit sharp reconstruction. The proved
`MOVING_BASE_RESPONSE_L1_BOUND` bounds the completion response. Their literal
difference is the real part `D_X(t)` of the corrected prime sum, so there is
one nonnegative `B` with

\[
\int_{-1}^{1}|D_X(t)|\,dt\le B\qquad(X\ge2).
\]

`SharpLocalL1` proves this composition and the exact response identity. The
completion bounds now live in `LanglandsAssembly.AHVRPNTCompactCorrection`
under their unchanged original global names. Its fixed-response dependency
imports the literal sharp source directly; the unrelated moving-Abel/GRH
provider chain is excluded by a native environment gate.

### 2. Read the actual prime sum on a shrinking window

`SharpCosine` proves the literal real-part formula

\[
\operatorname{Re}P_X(\sigma_X+it)
=\sum_{n=1}^{X}\Lambda(n)w_n\cos(t\log n).
\]

It also bounds the real part of the actual principal correction integral by
`U_X`, using the complex-power norm and decreasing integral/sum comparison.
For `0 < delta <= 1` and `|t| <= delta/log X`, all phases have absolute value
at most `delta`. `ShrinkingWindow` gives the cosine lower bound and averages
the pointwise inequality over that precise interval. Thus

\[
(1-\delta)S_X\le U_X+\frac{B\log X}{2\delta}.
\]

The principal correction is exactly the one in the native source. No boundary
term is invented or omitted when passing between response and prime sum.

### 3. Force arbitrarily large good finite prefixes

For any `c > 1`, choose

\[
\delta=\frac{c-1}{2c},\qquad
\eta=1-\delta,\qquad
\gamma=\eta c-1=\frac{c-1}{2}>0.
\]

If all prefixes from `N` through `X` satisfied `psi(n) >= c*n`, the finite
`WeightedPrefix` theorem would give `S_X >= c*U_X-c*N`. Combining this with
the preceding upper estimate bounds `gamma*U_X` by a logarithmic term and a
constant. `MovingWeight` proves, for `log X >= 16`,

\[
\frac{(\log X)^2}{32}\le X^{1/4}\le U_X.
\]

The first inequality is just the quadratic exponential Taylor term. The
explicit cutoff exceeds the logarithmic error: for nonnegative `K,J`, take
`T = 16 + 32*(K+J)/gamma`, choose a natural `M > exp T`, and put
`X = max M (max N 2)`. This produces the strict finite-prefix contradiction.

Consequently, for every `c > 1` and every natural cutoff `N`, there is an
actual natural index `n >= N` such that `psi(n) < c*n`. This is the cofinal
budget needed below; no ordinary PNT limit or raw-character error rate is
inserted into the chain.

### 4. Attach the native denominator and irrationality receivers

Choose `c = (1 + log(21)/3)/2`. The already proved numerical margin
`1 < log(21)/3` places `c` strictly above one and gives `3*c < log(21)`.
The finite identity `log(d_n) = psi(n)` then gives, at arbitrarily large indices,

\[
d_n^3\le21^n.
\]

The actual Beukers forms are positive integer linear forms in the actual value
`zetaThree`, with size bounded by a fixed constant times `(21/24)^n` at these
indices. The native cofinal receiver and the project's
`IrrationalityOperator.Intermediate.E01_integer_form_soundness` conclude
irrationality. The final adapter states the result for Mathlib's
`(riemannZeta (3 : ℂ)).re` as well.

## Source boundaries and verification

| Module | Proved responsibility |
| --- | --- |
| `SharpLocalL1` | Native duality and completion-response bounds give literal corrected local L1 control. |
| `SharpWeights` | Names the actual moving exponent, weights and finite sums. |
| `SharpCosine` | Identifies the actual complex prime sum and bounds its principal correction. |
| `ShrinkingWindow` | Proves restricted-integral averaging and the finite cosine inequality. |
| `WeightedPrefix` | Proves the finite weighted-prefix comparison and contradiction receiver. |
| `MovingWeight` | Proves power bounds and the explicit cutoff gap. |
| `SharpCofinal` | Assembles the cofinal psi budget, denominator control and actual irrationality implications. |
| `SharpSoftA` | Applies the existing sharp input axiom, with no new axiom. |

`SharpCofinalWorkCheck` audits the parameterized bridge chain.
`SharpSoftAWorkCheck` additionally checks the closed endpoints and requires
the one selected standing sharp axiom. The supporting L1, finite-prefix and
window checks are included in the complete sharp target.

The raw `NativeWorkCheck` and its compatibility target remain separate because
the raw selected environment deliberately excludes the standing sharp axiom.
All checks run only through immutable requests assigned to `leaner-e-08`.
Prepared code, a native work pass, historical-provider closure and final
certification are separate evidence states.

## Remaining source work

The coefficient-integrality bridge now uses the native integer Hasse polynomial,
and the three fixed-slice integrability proofs use direct polynomial continuity.
Finite-LCM clearing is direct. Their current native gate confirms that the
selected Beukers proof no longer uses the old binomial expansion or denominator
power lemmas. All ten analytic replacements and the shared producer passed
both complete routes at the current verified source.

The retained mathematical work is the finite coefficient contraction, the
Rodrigues integration-by-parts and Mobius substitution identities, the exact
double/triple-integral transfer, and the monomial/base-mass evaluation. These
remain proved theorem bodies. [NATIVE_NEXT.md](NATIVE_NEXT.md) records the
concrete next replacements. AHVRPNT supplies the arithmetic growth budget;
it does not itself supply these literal integer-form and integral identities.
