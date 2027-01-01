# JointCharges · exact ordinary density floor on Lean 4.33.0

The native target is `+CollatzDeltaOne.JointCharges.Unconditional.main:leanArts`.
The conclusion concerns the positive integers whose ordinary Collatz
orbit ever visits 1. The endpoint has no hypothesis. It asserts the
existence of their natural density δ and the inequalities 3 / 2^38053 ≤ δ ≤ 1.

* `Spine.Limit` identifies the count through n with the project's
  positive predecessor count below n+1 and applies prefix_limit.
* `Spine.Interval` uses the unrounded part of Rahil Banthia's
  [fast_count](https://github.com/anotb/collatz-density-local/blob/4054f88bfe7775b873b2da95805eb8a397bfb1f9/IntervalSolution.lean).
  Its counted starts belong to the open interval (n/3,n) and are odd.
  Forgetting both deadlines keeps the eventual hit.
* The existing finite_all induction gives 3(n+1) ≤ 2^38053 · count(n)
  for n ≥ 1. The density_floor theorem passes to the limit. Neither a
  finite witness for SingleDepth nor a law on arithmetic progressions
  occurs in this proof.

The root lock and the JointCharges adapter in
[Proofs433](Proofs433) select five
exact upstream source revisions. See the [credits](../CollatzDeltaOneBitwiseVisits/THIRD_PARTY/Interval433-NOTICE.txt)
and [native build prerequisites](../CollatzDeltaOneBitwiseVisits/README.txt).
Only sources and untrusted numerical proposals are used from the upstream
4.35 development. All imported proofs must elaborate under Lean 4.33.0.
A build of Spine.Limit alone checks the reduction, leaving the interval
estimate as a hypothesis. Only the complete target checks its discharge.
The entry prints the axiom dependencies of both results for review.

## Revision 2

The [first run](https://github.com/randogelist/test/actions/runs/53102847151/job/164439559319)
built Spine.Limit, then ended with exit 130. The new adapter is isolated
from the BitwiseVisits build. Its module list and data recipes follow
BitwiseVisits at 290a4ec02a48f41396106cedcd52af93a9d03e05.

Before compilation, [foundation.sh](Proofs433/tools/foundation.sh) adapts
imports and proof steps in the private staged copies of the Axiom Math
sources at the locked Foundation revision. It leaves the checkout untouched.
Two imports use their earlier Data paths. JC433PrefixFree contains the
same prefix-free predicate as upstream Mathlib. The remaining edits use
Lean 4.33 conditional lemmas, explicit conversion transparency, direct
subtraction identities and reductions of Int.toNat on four numerals.
The statement of main and the five Git revisions are unchanged.
This revision requires its own native check.

## Revision 3

The [r2 log](https://github.com/randogelist/test/actions/runs/53107423120/job/164453667220)
showed the first nine repaired modules build. The next nine failures are
the imports in [Prefix.lean](Prefix433/CollatzDeltaOne/JointCharges/Unconditional/Prefix.lean).
The small package in `Prefix433` uses only the native Mathlib and the
same Foundation source and adapter as the full job. Its target is
`+CollatzDeltaOne.JointCharges.Unconditional.Prefix:leanArts`.
It prints the axiom dependencies of a declaration in each module.
A prefix pass does not establish the density bound.

The changes preserve the endpoint, the native toolchain and the upstream
Git revisions. The guarded Foundation edits now cover the list length
inequality, exponent arithmetic, the cubic derivative calculation,
integer interval enumeration and the Pascal sums. Related occurrences
use the same conversion and integer reduction steps. The order instance
override applies to individual definitions so their finite tables remain
computable.

[conditionals.sed](Proofs433/tools/conditionals.sed) maps eight conditional
lemma names from Lean 4.35.0-rc2 to the corresponding Lean 4.33.0 names in
Init.Core and Init.SimpLemmas. The adapter runs on the private staging
trees, replacing hardlinks only for changed files. Neither the upstream
checkouts nor the shared BitwiseVisits files are edited.

Before native submission the text transformations were tested on 126
pinned Foundation modules, including all 66 paths with explicit guards.
The staged outputs matched the expected edits and the originals remained
unchanged. Altered and truncated test inputs failed their guards. This
checks the staging process only. See native job logs for Lean results.

## Revision 4

The [complete r2 log](https://github.com/randogelist/test/actions/runs/53107423120/job/164453667220)
records 22 Foundation module failures and ends with cancellation (exit 130).
The [r3 prefix](https://github.com/randogelist/test/actions/runs/53109771946/job/164460964120)
finished successfully on Leaner 2 with exit 0 at 2,210/2,210. All nine
declarations printed only `propext`, `Classical.choice` and `Quot.sound`.
The original prefix and its nine proof repairs are unchanged.

[PrefixLater.lean](Prefix433/CollatzDeltaOne/JointCharges/Unconditional/PrefixLater.lean)
checks the 13 later failures plus six consumers of the product estimates.
Its native target is `+CollatzDeltaOne.JointCharges.Unconditional.PrefixLater:leanArts`
in `Prefix433`. Six of those 13 failures involved conditional names and
three involved conversions of series proofs, both covered by the r3 adapter.
For the remaining four, revision 4

* reduces the eight possible integer indices explicitly before evaluating
  the 21 entries in `c3GapN_spec`,
* uses the two-hypothesis product estimates in `ChPenalty` and `Level.FormA.Cover`,
* uses the pointwise product estimate over extended nonnegative reals in
  `FcLateSurvival`.

The same product lemma changes apply at eight further uses in six modules.
The private staging check compared 136 locked source files against expected
outputs, including all 76 guarded paths. The original source files remained
unchanged and the guards rejected altered test inputs. Neither staging nor
a prefix build establishes the endpoint. The full native target still
needs its own successful result and axiom review.
