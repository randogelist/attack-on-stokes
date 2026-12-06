# Historical AHVRPNT input: exact provenance and remaining connection

Date: 2026-12-06. Historical source identity is based on source and recovered
record inspection. Separate native consumer work results are cited below;
no historical-provider certification or premise discharge is inferred.

## Current finding

Two separate native consumers now have exact assigned-worker passes:

| Consumer | Verified source | Selected input |
| --- | --- | --- |
| Raw arithmetic route, including all ten analytic and the Hasse/LCM cuts | `8165544d90638002991e22f137e5bada1bf8d7d9` | Principal `RawCharacterEstimate`, selected by `Zeta3Native.SoftA.AHVRPNT`. |
| Complete native sharp route | `8165544d90638002991e22f137e5bada1bf8d7d9` | Actual project `SharpReconstruction (1 : DirichletCharacter ℂ 1)`, selected by the existing `ahvrpntUnconditional` axiom. |

The raw input is a genuine intermediate conclusion in the historical AHVRPNT
package. The new sharp consumer proves a direct local-L1/cofinal-denominator
route to irrationality from the native project's actual sharp proposition.
It does not derive or invoke the ordinary PNT or assume the raw error bound.
The [current complete sharp pass](evidence/zeta3-sharp-arithmetic-20261206-e08-r2.json) checks
the entire implication with only the standard three axioms and checks each
closed endpoint with exactly the existing sharp axiom in addition.

Neither consumer imports and applies the historical capstone with its AHVR
premise. The exact cross-package identification/application from the historical
provider remains separate work. The native axiom's name, including the word
`Unconditional`, does not establish that historical connection or supply the
historical `ArithmeticHilbertVectorResolvent` hypothesis.
The shared arithmetic replacements also passed at that same source; their results are in
[NATIVE_ARITHMETIC.md](NATIVE_ARITHMETIC.md).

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

## What matches in the raw zeta-three consumer

The raw selector declaration is:

```lean
axiom Zeta3Native.SoftA.AHVRPNT :
  AttackOnZeta.Zeta3Framework.NativeArithmetic.RawCharacterEstimate
    (1 : DirichletCharacter ℂ 1)
```

Static comparison of the historical definitions and the original compiled raw
consumer source confirmed the following matches. The same definition bodies
are now owned by the native modules shown below. The only text normalizations were
whitespace, opened `Ioi` versus `Set.Ioi`, and the namespace qualification of
`twistCoeff`. This is source inspection, not a separately compiled
cross-package identity theorem.

| Definition | Historical source | Consumer source | Result |
| --- | --- | --- | --- |
| `twistCoeff` | `AHVRPrimeArithmetic.lean` | `LanglandsAssembly/AHVRArithmeticInput.lean` | Same character-times-von-Mangoldt definition |
| `principalIndicator` | `AHVRPrimeMellin.lean` | `Zeta3Native/ArithmeticInput.lean` | Same conductor-one pole indicator |
| `psiSum` | `AHVRPrimeMellin.lean` | `Zeta3Native/ArithmeticInput.lean` | Same finite sum over `Icc 0 floor(t)` |
| `psiError` | `AHVRPrimeMellin.lean` | `Zeta3Native/ArithmeticInput.lean` | Same centered arithmetic sum |
| `RawCharacterEstimate` | `AHVRPrimeBoundary.lean` | `Zeta3Native/ArithmeticInput.lean` | Same constants, quantifiers, log square, and square-root exponent |

The selected assumption therefore has the historical component's precise
principal-character conclusion:

\[
\exists L,C\ge0\;\forall x>1:\quad
|\psi(x)-x|\le C(L+\log x)^2\sqrt{x}.
\]

Its **proposition is matched to a historical intermediate conclusion**.
Its **provider proof is not imported or applied** in the raw consumer assembly.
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

Let H denote the historical `ArithmeticHilbertVectorResolvent`, R_hist its
principal raw estimate and S_hist its sharp-reconstruction conclusion. The
inspected historical source supplies

\[
H\Longrightarrow R_{\mathrm{hist}},\qquad
H\Longrightarrow S_{\mathrm{hist}}.
\]

Let R_native and S_native denote the actual propositions consumed by the two
native routes. Their verified implications are

\[
R_{\mathrm{native}}\Longrightarrow\operatorname{Irrational}(\zeta(3)),
\]

and

\[
S_{\mathrm{native}}\Longrightarrow
\bigl(\forall c>1\;\forall N\;\exists n\ge N:\ \psi(n)<cn\bigr)
\Longrightarrow\operatorname{Irrational}(\zeta(3)).
\]

The raw definitions were matched by source inspection as described above.
A compiled cross-package input identification and provider application are
not established merely by that comparison. In particular, this record does
not silently identify S_hist and S_native across their namespaces and package
foundations. The new complete sharp pass is evidence for the displayed native
input and its actual prime statistic.

Each closed wrapper selects its own one input axiom. The two wrappers do not
assume the conjunction of the raw and sharp inputs. No implication from sharp
reconstruction to the square-root raw estimate is claimed or needed.

## Remaining historical reconnection work

1. Import or replay the actual historical provider at
   `03d04eadf1a3f54943ee2020a54492f552deaab7`, retaining its explicit AHVR premise.
2. Prove the literal identification of the chosen historical conclusion with
   the selected native input, including its finite prime statistic, moving
   point, principal correction, test space and zero statistic where relevant.
3. Apply that identified provider to the already checked native irrationality
   implication, then run the exact composed theorem and its axiom audit on the
   assigned native worker.
4. Recover the historical receipt bytes and source binding before upgrading the
   historical pass report to independently matched evidence. Supply the AHVR
   premise before describing the resulting irrationality endpoint as
   unconditional.

The earlier inspection at
`attack-on-stokes@6c7874a63b82270440443526f668a5d8ae8522a7` found no completed
native sharp-to-cofinal bridge. That consumer gap was subsequently closed at
source `c5d486b73fce46949df708ea075482508e9b2119`, with its exact r6 evidence.
The remaining work above concerns historical provider identity and application,
not the now-proved native sharp-to-denominator implication.

The original raw soft-A r4 evidence remains scoped to its exact raw assumption.
The new sharp evidence remains scoped to the existing native sharp assumption.
Neither is promoted to an unconditional historical AHVR proof.
