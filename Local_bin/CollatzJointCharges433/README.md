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
