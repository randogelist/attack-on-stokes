# FrozenReduction on Lean 4.33.0

Build target `+CollatzDeltaOne.FrozenReduction.main:leanArts` in this directory.

The conclusion of `main` is unchanged from r1. The proof combines
`Project.of_interval` from the project with `interval_bound` from r1.
The latter uses the first part of [Banthia's fast_count](https://github.com/anotb/collatz-density-local/blob/4054f88bfe7775b873b2da95805eb8a397bfb1f9/IntervalSolution.lean).
The bound counts odd starts in the open interval (N/3,N). Forgetting the
deadlines gives a subset of the successful starts. Two disjoint-count
inductions then give 3(n+1) ≤ 2^38053 count(n) for every n ≥ 1.

The inclusive limit comes from `CollatzDeltaOne.prefix_limit`.
The separate `strengthened` theorem transfers that same limit to every
fixed progression and retains 3/2^38053 ≤ δ. The separate `finite_witness`
theorem specializes the upstream estimate at the symbolic scale.

The lock selects five exact source revisions. The shared
[Lean 4.33 source adapter](../../CollatzDeltaOneBitwiseVisits/Proofs433)
rebuilds the interval dependency using native integer proposals.
See the [build requirements](../../CollatzDeltaOneBitwiseVisits/README.txt),
[interval credit](../../CollatzDeltaOneBitwiseVisits/THIRD_PARTY/Interval433-NOTICE.txt)
and [progression credit](../../CollatzDeltaOneBitwiseVisits/THIRD_PARTY/BitwiseAP.txt).
The 4.35.0-rc2 parent package is left intact. Its compiled objects are not used.

This directory contains a candidate for a native work check. It records
no successful compilation or certification. The smaller project-only
`FrozenReduction.Unconditional.main` has a separate, weaker bound.
