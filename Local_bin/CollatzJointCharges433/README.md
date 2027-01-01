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

The root lock and the shared source adapter in
[Proofs433](../CollatzDeltaOneBitwiseVisits/Proofs433) select five
exact upstream source revisions. See the [credits](../CollatzDeltaOneBitwiseVisits/THIRD_PARTY/Interval433-NOTICE.txt)
and [native build prerequisites](../CollatzDeltaOneBitwiseVisits/README.txt).
Only sources and untrusted numerical proposals are used from the upstream
4.35 development. All imported proofs must elaborate under Lean 4.33.0.
A build of Spine.Limit alone checks the reduction, leaving the interval
estimate as a hypothesis. Only the complete target checks its discharge.
The entry prints the axiom dependencies of both results for review.
This source records no native result or certification.
