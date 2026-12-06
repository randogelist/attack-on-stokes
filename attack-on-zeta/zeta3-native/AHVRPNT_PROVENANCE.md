# Historical AHVRPNT input: exact provenance and remaining connection

Date: 2026-12-06. Scope: source and historical-record inspection; no new Lean
execution or certification.

## Finding

The r4 zeta-three proof assumes the **principal raw arithmetic estimate**.
That estimate is a genuine intermediate conclusion in the historical AHVRPNT
package. It is not the historical public sharp-reconstruction theorem's type.
The current selector named `Zeta3Native.SoftA.AHVRPNT` is a new axiom of the
raw-estimate conclusion; it does not apply the historical conditional provider.

The r4 native work pass remains valid for exactly that selected assumption.
It does not establish a native connection from the historical AHVRPNT capstone
or discharge the historical provider's AHVR hypothesis.

## Exact historical source

Repository: `randogelist/AHVRPNT`.
Inspected historical `main` commit:
`03d04eadf1a3f54943ee2020a54492f552deaab7`.
The separate default branch `semi_native_GRH` is not substituted for this source.

The [historical capstone](https://github.com/randogelist/AHVRPNT/blob/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPNT.lean)
has this exact hypothesis structure, inside namespace `AHVR`:

```lean
theorem zeroCountingMeasure_from_primePowers
    (hAHVR : ArithmeticHilbertVectorResolvent)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (f : C_c(ℝ, ℝ)) :
    Tendsto (fun X : ℕ => primeStatistic χ X f)
      atTop (𝓝 (zeroStatistic χ f))
```

The [historical closure audit](https://github.com/randogelist/AHVRPNT/blob/03d04eadf1a3f54943ee2020a54492f552deaab7/project/audit/Closure.lean)
checks that same explicit AHVR premise, expands the actual sharp prime
statistic and critical-line multiplicities, and prints the capstone's axioms.

The capstone's proof uses the historical arithmetic component in
[AHVRPrimeTruncatedImport.lean](https://github.com/randogelist/AHVRPNT/blob/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeTruncatedImport.lean):

```lean
theorem rawCharacterEstimate_of_importedFormula
    (hAHVR : ArithmeticHilbertVectorResolvent)
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) :
    RawCharacterEstimate χ
```

Its namespace is `AHVR.PrimeReconstruction`; the surrounding variables are
`{q : ℕ} [NeZero q]`. The proof obtains textbook Dirichlet GRH and the zero-count
bound from AHVR, then applies the truncated explicit formula. The original
capstone calls this theorem with the same `hAHVR`, character, and primitivity
proof. Thus the raw estimate is part of the historical proof itself.

## What matches in the zeta-three consumer

The current declaration is:

```lean
axiom Zeta3Native.SoftA.AHVRPNT :
  AttackOnZeta.Zeta3Framework.NativeArithmetic.RawCharacterEstimate
    (1 : DirichletCharacter ℂ 1)
```

Static comparison of the historical definitions and the compiled consumer
source confirms the following matches. The only text normalizations were
whitespace, opened `Ioi` versus `Set.Ioi`, and the namespace qualification of
the copied `twistCoeff`. This is source inspection, not a separately compiled
cross-package identity theorem.

| Definition | Historical source | Consumer source | Result |
| --- | --- | --- | --- |
| `twistCoeff` | `AHVRPrimeArithmetic.lean` | `Donors/SharpAHVRPNT.lean` | Same character-times-von-Mangoldt definition |
| `principalIndicator` | `AHVRPrimeMellin.lean` | `Zeta3Framework/NativeArithmetic.lean` | Same conductor-one pole indicator |
| `psiSum` | `AHVRPrimeMellin.lean` | `Zeta3Framework/NativeArithmetic.lean` | Same finite sum over `Icc 0 floor(t)` |
| `psiError` | `AHVRPrimeMellin.lean` | `Zeta3Framework/NativeArithmetic.lean` | Same centered arithmetic sum |
| `RawCharacterEstimate` | `AHVRPrimeBoundary.lean` | `Zeta3Framework/NativeArithmetic.lean` | Same constants, quantifiers, log square, and square-root exponent |

The selected assumption therefore has the historical component's precise
principal-character conclusion:

\[
\exists L,C\ge0\;\forall x>1:\quad
|\psi(x)-x|\le C(L+\log x)^2\sqrt{x}.
\]

Its **proposition is matched to a historical intermediate conclusion**.
Its **provider proof is not imported or applied** in the r4 assembly.
The axiom name alone cannot establish that connection.

## Historical pass evidence recovered

The original user-posted console output, dated 2026-11-27 at 06:41:22 UTC,
was recovered from prior conversation. It reported:

```text
[9635/9635] Built AHVRPNT
LOCAL_AHVR_PNT_RECONSTRUCTION_BUILD_AND_AXIOMS_PASS
```

and the local receipt path:

```text
C:\G4330\ahvr-pnt-4330-v1\runs\20261127T063810Z-c008d165\receipt.json
```

The retrieved user output did not include a source revision, the expanded
theorem type, or printed axiom lists. The receipt bytes were not recovered in
this inspection. The pinned source tree and its published archives contain
the build/audit specifications but no matching historical receipt. Accordingly,
this is an original historical pass report, not a newly independently verified
receipt-to-source binding. The recovered source and closure audit explicitly
retain the AHVR premise.

The historical capstone's actual proof uses the raw arithmetic component, so a
matching successful transitive-axiom audit of that capstone covers the
component's dependency chain. It still proves a theorem with the displayed
AHVR hypothesis; an implication's successful audit does not supply its premise.

## Correct logical statements

Let `H` denote the historical `ArithmeticHilbertVectorResolvent`, `R₁` the
principal raw estimate, and `S` the historical sharp-reconstruction conclusion.
The inspected historical source supplies

\[
H\Longrightarrow R_1,
\qquad H\Longrightarrow S.
\]

The r4 zeta-three work pass establishes

\[
R_1\Longrightarrow\operatorname{Irrational}(\zeta(3)),
\]

and closes its selected wrapper by assuming `R₁` as an axiom. It has not
implemented a provider application composing `H → R₁` with that receiver.
It also has not implemented `S → R₁` or a different native `S →` denominator
bridge. No implication from sharp reconstruction alone to the square-root
raw estimate is claimed.

## Exact reconnection work

For the historical **full AHVR provider**, import or replay its actual
`H → R₁` theorem and preserve `H` as an explicit input until its own provider
is supplied. Replacing that input by an axiom should use the exact historical
AHVR proposition, with its own stated scope and evidence.

For the historical **sharp-reconstruction conclusion**, use the fixed-test
cofinal-denominator route already developed in the B-Tier notes. The needed
bridge is only

\[
S\Longrightarrow
\forall N\;\exists n\ge N:\quad
\psi(n)\le\frac{\log21}{3}n.
\]

Then the existing pointwise LCM identity and bound, the checked Beukers
theorems, and a cofinal integer-form receiver suffice. Source inspection at
`attack-on-stokes@6c7874a63b82270440443526f668a5d8ae8522a7` found no completed
Lean implementation of this sharp-to-cofinal arithmetic bridge. The local
quadratic-test derivation is B-Tier work, not a native pass.

Neither route may be recorded as completed merely by renaming the current
raw-estimate axiom. The immutable r4 evidence remains scoped to its exact
raw-estimate assumption and source commit.
