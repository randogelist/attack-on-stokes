# N01 actual arithmetic attachment — uncompiled

The series-only bundle at aa705477da89ec63552a44de5433354138561035
was reported by the operator to have 2523 modules, after 3709 -> 3221 -> 2523
source-only contraction. No elaboration evidence.

This batch adds a core-only finite coefficient window and LCM kernel and
two independently staged replacements:
* PolynomialLattice: reconstruct the coefficient list as the exact original
  polynomial, identify core rational Horner evaluation with real evaluation,
  and invoke scaledEval_eq_rational for b != 0. Keep b = 0 cases, public
  signature, lattice floor and irrationality receiver unchanged.
* CanonicalNormalization: identify the original support LCM with the core
  finite-prefix LCM and delegate the private rational coefficient clearing
  proof to the new core theorem. Preserve the definition of denominator
  (important for the original RE structures and standard adapter).

The combined recipe is native-kernel/zeta7-replacements-n01_uncompiled.json.
It retains the prior QuadraticDecay and SquareBudget header-only candidates.
The initial series root may not reach SquareBudget; the planner records
unreachable staged replacements separately.

The core commonDenominator takes an LCM of reduced positive denominators,
including den(0)=1, and proves positivity and the exact universal divisibility
property. It does not substitute a product or change the canonical value.
The public compatibility lemmas are mathematical candidates and have not
been elaborated. The old theorem sources and original recipes are unchanged.

Run the existing static generator with --profile series and --recipe
native-kernel/zeta7-replacements-n01_uncompiled.json. Report the new exact
closure size; do not assume that arithmetic migration decreases file count.
The compatibility layer still imports Mathlib Polynomial and Real, and adds
three core-kernel modules. Any eventual native real completion is separate.
No compilation or kernel audit is authorized by this source publication.
