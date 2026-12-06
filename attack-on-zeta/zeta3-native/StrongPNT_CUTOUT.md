# Strong-PNT envelope cutout for native ζ(3)

## Scope and status

`StrongPNTEnvelope.lean` supplies the arithmetic handoff from an explicitly
provided strong prime-number theorem to an eventual upper bound on the literal
Mathlib `Chebyshev.psi`. The destination module is
`OddZetaConditional.Zeta3Native.StrongPNTEnvelope`; its declarations use namespace
`Zeta3Native`.

This source is prepared for the assigned remote Lean worker. It has not been
compiled in the assistant workspace or newly verified remotely. It adds no
axioms or proof placeholders. The provider theorem remains an explicit argument.

## Source provenance

The decay definition, envelope structure, and two Big-O adapters are extracted
from:

- Repository: `randogelist/Smoll-Reemanian`.
- Source commit: `533fd6aa43370a55c1f0f66383267e1216a7d863`.
- File: `SmollReemanian/StrongPNTPrimeAbelEnvelope.lean`.
- Source URL: https://github.com/randogelist/Smoll-Reemanian/blob/533fd6aa43370a55c1f0f66383267e1216a7d863/SmollReemanian/StrongPNTPrimeAbelEnvelope.lean

The source namespace is changed from `SmollReemanian` to `Zeta3Native`. Its
`StrongPNTShiftedTaylor` import and the unused Abel-summation declarations are
omitted. A static traversal of the original import graph reached 110 project
modules; this cutout imports only Mathlib.

The new declarations are `strongPNTDecay_tendsto_zero`, the two methods
`StrongPNTExplicitBound.eventually_abs_psi_sub_le` and
`StrongPNTExplicitBound.eventually_psi_le_linear`, and the direct theorem
`eventually_psi_le_linear_of_literatureHypothesis`. These additions carry no
claim of inherited compilation evidence.

## Exact input and output

The provider supplies the proposition

\[
\exists c>0,\qquad
\psi(x)-x=O\!\left(x\exp\!\left[-c(\log x)^{1/2}\right]\right)
\quad (x\to+\infty).
\]

`strongPNTExplicitBound_of_literatureHypothesis` obtains a nonnegative amplitude,
a positive rate, a threshold at least one, and the corresponding pointwise
absolute-error estimate beyond that threshold.

For every real `ε > 0`, `D.eventually_abs_psi_sub_le ε hε` yields

\[
|\psi(x)-x|\le\varepsilon x
\quad\text{eventually},
\]

and `D.eventually_psi_le_linear ε hε` yields

\[
\psi(x)\le(1+\varepsilon)x
\quad\text{eventually}.
\]

The direct conditional theorem composes these steps without exposing the
envelope witness to callers. Natural-index callers can transport this real
eventual statement along `tendsto_natCast_atTop_atTop`. The LCM bridge can then
use Mathlib's exact `Chebyshev.psi_eq_log_lcmUpto` identification. That LCM
bridge is assembled separately.

These are eventual existence statements. The existential Big-O input by itself
does not provide numerical values for the threshold, amplitude, or rate.

## Foundation and static dependencies

- Lean: `leanprover/lean4:v4.33.0`.
- Mathlib: `db584cd6d46c92f209a44c0f1c829460d327499d`.
- External project imports: none.
- Prime-counting/PNT intermediate: none.
- RH, W9, xi, or spectral prerequisites: none.

Explicit imports are:

1. `Mathlib.NumberTheory.Chebyshev`.
2. `Mathlib.Analysis.Asymptotics.Defs`.
3. `Mathlib.Analysis.Real.Sqrt`.
4. `Mathlib.Analysis.SpecialFunctions.Log.Basic`.
5. `Mathlib.Analysis.SpecialFunctions.Pow.Real`.
6. `Mathlib.Tactic.NormNum`.
7. `Mathlib.Tactic.Ring`.

The pinned Mathlib source was statically checked for these limiting ingredients:

| Ingredient | Pinned source location |
| --- | --- |
| `Real.tendsto_sqrt_atTop` | `Mathlib/Analysis/Real/Sqrt.lean` |
| `Real.tendsto_log_atTop` | `Mathlib/Analysis/SpecialFunctions/Log/Basic.lean` |
| `Real.tendsto_exp_neg_atTop_nhds_zero` | `Mathlib/Analysis/SpecialFunctions/Exp.lean` |
| `Real.sqrt_eq_rpow` | `Mathlib/Analysis/SpecialFunctions/Pow/Real.lean` |

The decay proof composes logarithm, square root, positive scalar multiplication,
and negative exponential limits. Multiplying by the fixed amplitude gives an
eventually arbitrarily small relative error. The final upper-bound step is
ordinary ordered-ring arithmetic.

## Verification handoff

Compile this module against the pinned existing package on the assigned worker,
then compile its downstream LCM and irrationality adapters. A source preparation
or a successful check of a conditional theorem does not discharge the explicit
provider hypothesis.
