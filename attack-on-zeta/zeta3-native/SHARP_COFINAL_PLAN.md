> Implementation update: the complete literal source assembly is now prepared in
> `SharpCofinal.lean`; see [SHARP_NATIVE.md](SHARP_NATIVE.md). The following plan
> records its derivation. A matching native full-route check is still required.

# Sharp AHVRPNT to cofinal denominator control by a shrinking height window

Date: 2026-12-06. Target: B-Tier mathematical derivation and source integration plan.

This document adds no axiom and changes no existing Lean theorem. The selected
`SoftA.AHVRPNT : RawCharacterEstimate 1` route remains unchanged. The proposed
new route takes the literal principal sharp-reconstruction proposition as an
explicit hypothesis. Its new window and finite-arithmetic bridges are not yet
claimed to have passed Lean.

## 1. Proposed result and why this is a substantial additional cut

Let `chi1 = (1 : DirichletCharacter Complex 1)`. The proposed theorem is

```lean
theorem cofinal_psi_budget_of_principal_sharp
    (hSharp : LanglandsAssembly.AHVRPNTSharpCutoff.SharpReconstruction
      (1 : DirichletCharacter ℂ 1))
    (c : ℝ) (hc : 1 < c) :
    ∀ N : ℕ, ∃ n : ℕ, max N 1 ≤ n ∧
      Zeta3Native.FiniteArithmetic.psi (n : ℝ) < c * (n : ℝ)
```

This would feed the existing cofinal denominator receiver with
`c = Real.log 21 / 3`. The resulting separate conditional theorem would be

```lean
theorem irrational_of_principal_sharp
    (hSharp : LanglandsAssembly.AHVRPNTSharpCutoff.SharpReconstruction
      (1 : DirichletCharacter ℂ 1)) :
    Irrational Zeta3Native.zetaThree
```

The new route would bypass the full-AHVR-to-GRH-to-truncated-explicit-formula
arithmetic branch. It does not assert that sharp reconstruction implies the
square-root raw estimate. It obtains only the cofinal first-order budget that
the irrationality receiver actually consumes.

The derivation below reuses existing project proofs of local L1 boundedness
and bounded completion correction. It avoids constructing a special compact
test, evaluating its Fourier transform, or proving that transform monotone.
It also avoids an ordinary PNT conclusion, uniform convergence over moving
tests, and asymptotic evaluation of a moving integral.

## 2. Exact source revision and already available theorem bodies

The following project sources were inspected at
`randogelist/attack-on-stokes@6c7874a63b82270440443526f668a5d8ae8522a7`.
Availability below means an actual source proof body was inspected; this
document does not supply a new worker result for those modules.

### 2.1 Reconstruction gives a uniform local L1 bound

Source:
[AHVRPNTSharpCutoffDuality.lean](https://github.com/randogelist/attack-on-stokes/blob/6c7874a63b82270440443526f668a5d8ae8522a7/langlands-assembly/LanglandsAssembly/AHVRPNTSharpCutoffDuality.lean).

The exact endpoint, in namespace
`LanglandsAssembly.AHVRPNTSharpCutoff`, is

```lean
theorem AHVRPNT_TO_LOCAL_L1_BOUNDEDNESS_NATIVE_DUALITY
    {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (h : SharpReconstruction χ) :
    LocalL1Bound χ
```

The definitions in
[AHVRPNTSharpCutoffClosure.lean](https://github.com/randogelist/attack-on-stokes/blob/6c7874a63b82270440443526f668a5d8ae8522a7/langlands-assembly/LanglandsAssembly/AHVRPNTSharpCutoffClosure.lean)
are

```lean
def localL1 (r : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ t in Set.Icc (-T) T, |r t|

def LocalL1Bound {q : ℕ} (χ : DirichletCharacter ℂ q) : Prop :=
  ∀ T : ℝ, 0 < T → ∃ C : ℝ, 0 ≤ C ∧
    ∀ X : ℕ, localL1 (approxResponse χ X) T ≤ C
```

There is no extra duality-provider hypothesis in the native endpoint. Its
proof constructs the compact-cutoff integral functional and its norm bound,
then invokes Banach-Steinhaus on the scalar convergence supplied by
`SharpReconstruction`. Each scalar convergence uses one fixed compact test.

Only `T = 1` will be used below. The constant obtained is a finite real number.
No numerical value or effective extraction of it is asserted.

### 2.2 The completion correction is uniformly bounded

Source:
[AHVRPNTMovingAbelUniformBase.lean](https://github.com/randogelist/attack-on-stokes/blob/6c7874a63b82270440443526f668a5d8ae8522a7/langlands-assembly/LanglandsAssembly/AHVRPNTMovingAbelUniformBase.lean).

In namespace `LanglandsAssembly.AHVRPNTMovingAbelUniformBase`, the available
theorem bodies include

```lean
theorem COMPLETION_CORRECTION_COMPACT_BOUND
    {q : ℕ} (χ : DirichletCharacter ℂ q) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ b : ℝ, b ∈ Set.Icc (0 : ℝ) (width 2) →
      ∀ t : ℝ, t ∈ Set.Icc (-T) T →
        ‖completionCorrection χ (point b t)‖ ≤ C

theorem MOVING_BASE_RESPONSE_L1_BOUND
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T : ℝ) (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ X : ℕ, 2 ≤ X →
        localL1 (fixedResponse χ 1 (width X)) T ≤ C
```

The same module proves
`FIXED_RESPONSE_ONE_EQ_COMPLETION_CORRECTION`. Its right side is the real
part of the correction at `point b t`. The proof of the compact bound works
on `0 ≤ b ≤ width 2`: the point has real part at least one half, and the
Gamma/digamma argument has positive real part. The principal reciprocal term
therefore has no pole on this rectangle.

### 2.3 What these two endpoints supply together

Define the literal real corrected prime response

\[
D_X(t)=\Re\bigl(\operatorname{correctedPrimeSum}
  (\chi_1,X,\operatorname{responsePoint}(X,t))\bigr).
\]

The definition of `approxResponse` gives

\[
D_X(t)=\Re C(\operatorname{responsePoint}(X,t))
       -\operatorname{approxResponse}(\chi_1,X,t).
\]

The two existing bounds and the integral triangle inequality consequently
give the new small adapter target

\[
\boxed{\exists B\ge0\;\forall X\in\mathbb N,\ X\ge2:\quad
  \int_{-1}^{1}|D_X(t)|\,dt\le B.}
\tag{L1}
\]

Continuity/integrability must be carried explicitly through this adapter.
The existing source proves `AHVRPNT_APPROX_RESPONSE_CONTINUOUS`; the correction
continuity and fixed-response integrability are also proved in the cited
modules. The default value of a nonintegrable Lean integral must not be used
as a substitute for these facts.

## 3. Literal cutoff, pole correction, and real-part identity

The inspected source defines exactly

```lean
def width (X : ℕ) : ℝ := (Real.sqrt (Real.log (X : ℝ)))⁻¹
def point (b t : ℝ) : ℂ := ⟨1 / 2 + b, t⟩
def responsePoint (X : ℕ) (t : ℝ) : ℂ := point (width X) t

def primeSum {q : ℕ} (χ : DirichletCharacter ℂ q)
    (X : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (X + 1), LSeries.term (twistCoeff χ) s n

def correctedPrimeSum {q : ℕ} (χ : DirichletCharacter ℂ q)
    (X : ℕ) (s : ℂ) : ℂ :=
  primeSum χ X s -
    (if q = 1 then (∫ u in (1 : ℝ)..(X : ℝ), (u : ℂ) ^ (-s)) else 0)
```

Thus the principal main term is precisely the interval integral from 1 to X.
There is **no additional boundary term in this definition**. The principal
`s⁻¹` term is part of `completionCorrection` and has already been accounted
for in (L1); it must not be subtracted a second time.

Pinned Mathlib
[LSeries/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/NumberTheory/LSeries/Basic.lean)
defines `LSeries.term f s 0 = 0`, and for nonzero n defines the term as
`f n / (n : ℂ)^s`. It also supplies `LSeries.term_def₀`, expressing the
term as `f n * (n : ℂ)^(-s)` when `f 0 = 0`.

At conductor one the character value is one, including its value in `ZMod 1`.
The zero term of the L-series vanishes; `vonMangoldt 0 = 0` and
`vonMangoldt 1 = 0` remove any indexing ambiguity. The finite upper endpoint
is inclusive: the sum runs through n = X.

Write x = (X : real), and for X >= 2 put

\[
\sigma_X=\frac12+\frac1{\sqrt{\log x}}.
\]

The exact new real-part identity to implement is

\[
\boxed{D_X(t)=
  \sum_{n=1}^{X}\Lambda(n)n^{-\sigma_X}\cos(t\log n)
  -\int_1^x u^{-\sigma_X}\cos(t\log u)\,du.}
\tag{R}
\]

For positive u, this uses
`Re ((u : complex)^(-(sigma + i*t))) = u^(-sigma) * cos(t*log u)`.
The sign in the cosine is harmless because cosine is even, but must be
normalized explicitly in Lean. Moving the real part through the interval
integral requires the integrability of the complex power on the positive
finite interval. No Mellin integration by parts is used, so no Mellin endpoint
term enters (R).

## 4. A single-cutoff shrinking-window inequality

Fix real c > 1 and define

\[
\delta=\frac{c-1}{2c},\qquad
\eta=1-\delta=\frac{c+1}{2c},\qquad
\gamma=c\eta-1=\frac{c-1}{2}.
\]

Then `0 < delta < 1/2`, `0 < eta < 1`, and `gamma > 0`.

For the remainder of this section fix an integer X with log x >= 16. In
particular X >= 2, and

\[
\frac12\le\sigma_X\le\frac34.
\tag{S}
\]

Use the height window

\[
a_X=\frac\delta{\log x},\qquad [-a_X,a_X]\subseteq[-1,1].
\]

For `1 <= n <= X` and `|t| <= a_X`,
`|t log n| <= delta`. The elementary cosine bound

\[
\cos y\ge1-|y|
\]

therefore gives `cos(t log n) >= eta`. A pinned provider for the elementary
bound is `Real.abs_cos_sub_cos_le y 0` in
[Trigonometric/Bounds.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/SpecialFunctions/Trigonometric/Bounds.lean).

Define, for this fixed X,

\[
w_X(u)=u^{-\sigma_X}\quad(u\ge1),\qquad
S_X=\sum_{n=1}^{X}\Lambda(n)w_X(n),\qquad
U_X=\sum_{n=1}^{X}w_X(n),\qquad
W_X=\int_1^x w_X(u)\,du.
\]

The nonnegativity of each von Mangoldt coefficient and (R) give pointwise on
the window

\[
\eta S_X\le W_X+D_X(t)\le W_X+|D_X(t)|.
\]

Here the continuous main term is at most W_X because cosine is at most one
and the real power is nonnegative. Integrating over the window and using (L1)
yields

\[
2a_X\eta S_X\le2a_XW_X+B.
\]

Since a_X > 0, and decreasing positive weights give
`W_X <= sum_(n=1)^(X-1) w_X(n) <= U_X`, we obtain

\[
\boxed{\eta S_X\le U_X+K\log x,\qquad K=\frac B{2\delta}.}
\tag{W}
\]

All statements in this section concern one fixed X. No test is passed into
sharp reconstruction while depending on X: its all-fixed-tests clause has
already supplied the uniform L1 bound by the existing Banach-Steinhaus proof.
The shrinking indicator window is used only in an ordinary integral inequality.

## 5. Finite prefix arithmetic supplies a good index

Let `1 <= N <= X`, and suppose for contradiction that

\[
\psi(k)\ge ck\qquad(N\le k\le X).
\tag{P}
\]

Here psi is exactly `Zeta3Native.FiniteArithmetic.psi` at natural arguments.
Its zero term vanishes, so it is the prefix sum of the same Lambda coefficients
used in S_X. Since Lambda is nonnegative, every prefix satisfies

\[
\psi(k)-ck\ge-cN\qquad(1\le k\le X).
\]

Finite summation by parts gives

\[
S_X-cU_X=(\psi(X)-cX)w_X(X)
 +\sum_{k=1}^{X-1}(\psi(k)-ck)(w_X(k)-w_X(k+1)).
\]

For this fixed X, the weights are nonnegative and decreasing. Thus

\[
S_X-cU_X\ge-cN\left(w_X(X)+
  \sum_{k=1}^{X-1}(w_X(k)-w_X(k+1))\right)
 =-cNw_X(1)=-cN.
\tag{A}
\]

Combining (W) and (A), using eta > 0, gives

\[
\gamma U_X\le K\log x+\eta cN.
\tag{G}
\]

The finite `WeightedPrefix.lean` certificate under development isolates this
argument. Its intended interface accepts nonnegative coefficients, nonnegative
decreasing weights bounded by one on `Icc 1 X`, a weighted upper inequality,
and the strict opposite of (G). It returns an index n in `Icc N X` whose
prefix is strictly less than c*n. This finite lemma needs no AHVR proposition,
integral, logarithm, or prime-counting theorem.

## 6. An explicit finite threshold contradicts the gap inequality

By (S), for every `1 <= n <= X`,

\[
w_X(n)\ge x^{-\sigma_X}\ge x^{-3/4}.
\]

There are exactly X terms, hence

\[
U_X\ge x^{1/4}.
\]

Let t = log x. The quadratic exponential Taylor bound gives

\[
x^{1/4}=e^{t/4}\ge\frac{(t/4)^2}{2}=\frac{t^2}{32}.
\tag{T}
\]

The precise pinned provider is
`Real.pow_div_factorial_le_exp (x := t / 4) hnonneg 2` in
[Complex/Exponential.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Complex/Exponential.lean).
Its x argument is explicit through a surrounding section binder.

Put `D = eta*c*N`, and choose an integer X with `X >= max N 2` and

\[
\log x\ge\max\left(16,\ 1+\frac{32(K+D)}\gamma\right).
\tag{X}
\]

Such an integer exists by the Archimedean property, for example by taking an
integer at least the exponential of the displayed real threshold and at least
`max N 2`. Because t > 32(K+D)/gamma and t >= 1,

\[
\gamma U_X\ge\frac{\gamma t^2}{32}
 >(K+D)t\ge Kt+D,
\]

contradicting (G). Therefore some integer n with `N <= n <= X` satisfies
`psi(n) < c*n`.

For an arbitrary starting cutoff N0, apply this construction with
`N = max N0 1`. This proves the full cofinal conclusion in Section 1. The
dependence of sigma on X is preserved at every step: the finite prefix
inequality uses one weight sequence w_X after that single X has been chosen.

The formula (X) is explicit in the finite L1 bound B. Qualitative sharp
reconstruction does not supply a numerical value of B, so the derivation does
not by itself produce a computable numerical bound for the next good index.

## 7. Attach the unchanged zeta-three receiver

Take `c = Real.log 21 / 3`, whose strict margin above one is already proved by
`NativeReceiver.one_lt_log_twentyone_div_three`. The new cofinal psi theorem
and `3*c = log 21` feed

```lean
Zeta3Native.NativeReceiver.cofinalDenominatorBound_of_psi_budget
```

using the existing finite identity
`FiniteArithmetic.log_denominator_eq_psi`. Strict psi bounds may be weakened
to the non-strict inequalities that this interface accepts. The receiver then
gives `Irrational zetaThree` from
`NativeReceiver.irrational_of_cofinal_twentyone_denominator`.

Every good denominator index is an index of the actual retained Beukers
family. Its positivity, integrality, and geometric bound hold at every index,
so no intersection of independently cofinal sets is required.

## 8. Full remaining Lean obligations and proposed order

| Edge | Precise work | Present status |
| --- | --- | --- |
| Sharp to response L1 | Apply `AHVRPNT_TO_LOCAL_L1_BOUNDEDNESS_NATIVE_DUALITY` at chi1 and T=1 | Existing project theorem body |
| Correction bound | Apply `MOVING_BASE_RESPONSE_L1_BOUND` and its exact cutoff-one identity | Existing project theorem bodies |
| Corrected response L1 | Triangle inequality, real-part identity, integrability, constants uniform in X>=2 | Assigned implementation; no result asserted here |
| Literal cosine readout | Prove (R), including n=0 removal, inclusive cutoff, principal character, complex powers, and real part of interval integral | New finite/analytic normalization required |
| Window positivity | Derive the cosine bound for every t in the shrinking window and every n in Icc1X | New elementary inequality required |
| Window integration | Restrict the fixed-window L1 bound to the smaller interval, integrate constants with length 2a, and divide by a>0 | New ordinary integral argument required |
| Main-term comparison | Prove W_X<=U_X using decreasing weights on positive unit intervals | New finite rectangle comparison required |
| Prefix certificate | Prove the finite weighted-prefix witness theorem underlying (A)-(G) | Assigned independent `WeightedPrefix.lean` work; no result asserted here |
| Moving sigma budget | From log X>=16 prove 1/2<=sigma_X<=3/4, positive weights, antitonicity, w_X(1)=1, and U_X>=X^(1/4) | New elementary real-power facts required |
| Explicit large cutoff | Use the quadratic Taylor bound and an Archimedean natural cutoff satisfying (X) | New elementary threshold assembly required |
| Actual psi alignment | Identify the finite Lambda prefix with `FiniteArithmetic.psi (n:real)` | New finite indexing adapter required |
| Final attachment | Instantiate c=log21/3 and the existing denominator/Beukers receiver | Short composition after preceding edges |
| Source/audit integration | Check the separate target with no added project axiom in its theorem dependencies | Assigned native-worker work still required |

The smallest useful arithmetic edge is the finite weighted-prefix witness
theorem. The next independent analytic module can define the entirely real
cosine discrepancy and prove the single-cutoff inequality (W), with explicit
`IntegrableOn` and local-L1 hypotheses. Its later source adapter must prove
those hypotheses for the actual corrected prime response; they must never
be installed as additional global axioms.

The real-part identity needs only finite sums, complex power identities, and
commutation of a continuous real-linear map with an integrable interval
integral. The window bound adds cosine Lipschitz control, interval restriction,
and elementary integral comparison. It has no new zero-counting or complex
contour argument. This is a plausible bounded next module, but no precise
compiler time or proof-line estimate is asserted before implementation.

## 9. Package boundaries and alternative historical-provider attachment

A separate sharp-input receiver can import `NativeReceiver` together with
the actual Langlands sharp modules. It does not need `SoftA` or its selected
Raw axiom. Before shared-definition extraction, the original Langlands sharp
module and zeta `ArithmeticInput` both declare
`LanglandsAssembly.AHVRPNTSharpCutoff.twistCoeff`, so a joint import would cause
a duplicate declaration. The assigned integration resolves this by extracting
the unchanged global definition into a thin
`LanglandsAssembly.AHVRArithmeticInput` module, imported by both consumers.
That extraction must preserve the exact body and leave donor axioms outside
the selected Raw import path; it requires its own compatibility check.

The inspected `langlands-assembly/lakefile.toml` has only the same pinned
Mathlib dependency, so a separate package dependency has no source-level
cycle with the zeta package. Broad project imports and their standing axioms
still require a strict theorem-dependency check. They must not be added to
the current native import-exclusion target merely to host this side theorem.

The other honest next step is a separate conditional
`AHVR.ArithmeticHilbertVectorResolvent -> Irrational zetaThree` theorem using
the historical raw-estimate provider. That is a small mathematical adapter,
but its current packaging cost is larger:

- AHVRPNT source pin: `03d04eadf1a3f54943ee2020a54492f552deaab7`.
- Its Lean toolchain is 4.33.0 and its Mathlib pin is the same
  `db584cd6d46c92f209a44c0f1c829460d327499d`; no version change is needed.
- The inspected raw-provider import closure includes 23 local source files
  including `DonorPsiCenter`, approximately 2,646 lines, plus 20 pinned
  truncated-Perron donor modules recorded in `upstream.json`.
- Those 20 donor source files occupy 227,509 bytes in the archived companion
  package. The recorded upstream revision is
  `leanprover-community/riemann-hypothesis@40e56bab026552e089d7afcfeff08d2defb9c005`.
- The required base imports `AHVRCharacter`, `AHVRBuild`, and `AHVRAssembly`
  belong to the separate path dependency `../../ahvr-4330-v1/project`.
  The manifest also records GRH, HVRThree, and HVRResolvent path dependencies.
  Twelve AHVR base source identities are listed in the historical manifest;
  their source bytes were not recovered in this bounded lookup.

The relevant historical sources are
[AHVRPrimeTruncatedImport.lean](https://github.com/randogelist/AHVRPNT/blob/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeTruncatedImport.lean),
[lakefile.toml](https://github.com/randogelist/AHVRPNT/blob/03d04eadf1a3f54943ee2020a54492f552deaab7/project/lakefile.toml),
[lake-manifest.json](https://github.com/randogelist/AHVRPNT/blob/03d04eadf1a3f54943ee2020a54492f552deaab7/project/lake-manifest.json),
and [upstream.json](https://github.com/randogelist/AHVRPNT/blob/03d04eadf1a3f54943ee2020a54492f552deaab7/upstream.json).

An already staged compatible E-worker dependency tree would make that
attachment much smaller. Its availability has not been inspected here and
must not be assumed. The proposed shrinking-window route instead starts at
the existing literal sharp reconstruction endpoint and does not require the
full historical AHVR source dependency tree.

Neither route discharges its displayed AHVR or sharp-reconstruction premise.
Neither changes the existing selected Raw axiom or its closed zeta-three
theorem. All new closure claims require their own matching worker evidence.

## Current source implementation checkpoint

The present native-kernel batch prepares separate complete Lean proof bodies
for the corrected-prime-sum local-L1 bridge (`SharpLocalL1`), the finite
weighted-prefix certificate (`WeightedPrefix`), and the shrinking-window
averaging/cosine inequalities (`ShrinkingWindow`). Their independent targets
and current evidence boundary are in [NATIVE_KERNEL.md](NATIVE_KERNEL.md).
No compiler pass or complete sharp-to-irrationality linkage is inferred from
this paper derivation. The literal cosine readout, main-term comparison,
moving-exponent estimates and cofinal assembly remain explicit next edges.
