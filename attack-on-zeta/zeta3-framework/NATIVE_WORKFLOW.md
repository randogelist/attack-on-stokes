# Two-stage project nativisation and bridge reassembly

User-selected workflow, 2026-12-06. Scope: the ζ(3) chain.
The preserved original unconditional theorem remains available as the baseline.

## Stage 1 — Project nativisation

Identify the edges of the original proof and cut each implementation at its
mathematical interface. Choose an exact native project endpoint as the
replacement axiomatic input. Keep the definitions, parameters and hypotheses
needed to state that endpoint; the provider's proof implementation stays
behind the cut.

For each cut record:

1. Original role and receiving statement.
2. Native endpoint, exact type, source revision and selected assumptions.
3. Literal objects, normalization and parameter ranges.
4. The bridge needed from the native output to the receiving statement.
5. Whether that bridge already has a complete B-Tier derivation.

A selected native provider is an input to this work. Re-proving that provider
or importing its entire proof dependency closure is not the task of Stage 2.
Where an output is specialized using another standing project input, record
that specialization explicitly.

Finish the edge inventory for a replacement pass before assembling its
bridges. Prioritize replacements whose arithmetic or identification bridge
can actually be derived. Retain the old provider for roles whose native
replacement still has an open construction problem.

## Stage 2 — Bridge reassembly

Connect the fixed endpoints by proving the required arithmetic and
reidentification statements. Typical bridge work is:

- identify the actual ζ value, measure, character sum or moment functional;
- match integer cutoffs, signs, scaling constants and normalizations;
- clear rational denominators and identify integer coefficients;
- transport positivity and prove strict nonvanishing;
- combine a cofinal arithmetic budget with an analytic error estimate;
- compose the resulting witnesses with the irrationality criterion.

Each bridge has an explicit source endpoint and receiving endpoint.
A bridge is complete at B-Tier when its implication is fully derived on
paper. Lean encoding and matching native work evidence are recorded
separately. Open bridge conclusions are not installed as additional
axioms merely to finish the composition.

The two stages repeat for successive replacements. The earlier S0–S6 list is
now a list of replacement passes, not seven competing top-level stages.

## First pass: the denominator branch

### Stage 1 cut now prepared

Original role:
PNT → prime-counting bound → LCM growth bound.

Selected native replacement:
the principal `RawCharacterEstimate` output of the full AHVR framework.

The new source
[`NativeArithmetic.lean`](../OddZetaConditional/Zeta3Framework/NativeArithmetic.lean)
contains the literal arithmetic definitions and one explicit input:

```lean
axiom principalRawCharacterEstimate :
  RawCharacterEstimate (1 : DirichletCharacter ℂ 1)
```

This is the principal specialization of
`AHVR.PrimeReconstruction.rawCharacterEstimate_of_importedFormula`
under the standing full AHVR input. Its source is
`AHVRPNT@03d04eadf1a3f54943ee2020a54492f552deaab7`.
The historical theorem has a full-AHVR premise; the admitted specialization
records that input. Weak sharp AHVRPNT is a separate alternative provider.

The local extracted definitions are literal copies, with a separate
namespace. The copied sharp donor's `twistCoeff` has the same defining
expression as the historical arithmetic source. This avoids importing the
full provider proof closure while preserving the arithmetic receiving type.

No denominator bound, integer-form construction, nonvanishing conclusion,
or irrationality conclusion is declared as an axiom in this cut.

### Stage 2 reassembly now derived at B-Tier

The complete argument is in
[`bridges/DENOMINATOR_REASSEMBLY_B_TIER.md`](bridges/DENOMINATOR_REASSEMBLY_B_TIER.md):

1. The principal literal `psiError` at integer n is
   `(sum_{m<=n} Lambda(m) - n : Complex)`.
2. Prime-power factorization gives
   `log(lcm(1,...,n)) = sum_{m<=n} Lambda(m)`.
3. The native square-root/log-squared estimate gives
   `d_n^3 < 21^n` eventually, hence cofinally.
4. The retained Beukers arithmetic, positivity and geometric bound give
   `0 < d_n^3*JJ(n) <= 2*zeta(3)*(7/8)^n` at those same good indices.
5. The positive integer-gap argument yields irrationality.

This is a complete B-Tier replacement of the original PNT branch, relative
to the selected native quantitative endpoint and the retained exact Beukers
data. Its Lean bridge has not yet been compiled. The original unconditional
theorem is not used to prove any bridge hypothesis.

## Edge inventory for subsequent passes

| Edge | Original role | Native project candidate | Receiving bridge / state |
| --- | --- | --- | --- |
| E01 | Prime growth controls denominators | Principal full-AHVR raw estimate | Literal ψ and LCM bridge; complete B-Tier derivation |
| E02 | Alternative denominator provider | Literal sharp AHVRPNT | Fixed quadratic test and Abel bridge; prior B-Tier derivation |
| E03 | Integral construction produces an affine ζ3 form | Literal AHVR Poisson identities, HVR moments, Euler/moment identities | Actual measure, completion and polynomial readout identification |
| E04 | Partial fractions provide integer clearing | Project rational-moment and polynomial arithmetic | Exact clearing factor and integer coefficient construction |
| E05 | Integral positivity gives nonvanishing | HVR positivity with a chosen admissible kernel | Readout identification and strict sign; kernel dependent |
| E06 | Beukers decay makes cleared forms small | Quantitative AHVR bounds and a constructed filter family | Decay after clearing at the same good indices; family remains open |
| E07 | Small integer forms imply irrationality | Saved integer-linear-form criterion | Cofinal smallness → integer contradiction; complete B-Tier derivation |

E03–E06 are candidates for the later cuts. The first pass retains the
original Beukers data until a native provider and its bridge are available.
Abstract HVR or principal AHVR data must be connected to the literal
objects used by the theorem before that replacement is credited.

## Formal packaging after a B-Tier bridge

The alternative's receiving theorem should retain explicit native input
parameters. A separate specialization applies the selected project axioms.
The independent baseline remains the original unconditional theorem.

All composed formal modules must share one pinned compatible environment.
The baseline is Lean 4.18; the framework package is Lean 4.33. This is a
formal integration obligation, not a reason to reopen the proofs of the
selected native providers.

The original request `zeta3-original-20261206-e08-r1` is unchanged. This
workflow revision neither observes its result nor submits a new job.
