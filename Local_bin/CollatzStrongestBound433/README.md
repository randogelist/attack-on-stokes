# StrongestBound r8 on Lean 4.33.0

This package uses the ordinary Collatz map. The target density is the limit
of the number of positive integers at most N whose orbit reaches 1, divided
by N. A progression of length N uses the indices 0 through N − 1.

## Full target

Build `+CollatzDeltaOne.StrongestBound.Unconditional.main:leanArts` from this directory.
The theorem `CollatzDeltaOne.StrongestBound.Unconditional.main` has no hypotheses.
It asks Lean to verify a common density on every fixed residue class,
the lower bound 3 / 2^38053, and both strict r5 lower bounds.

* `Spine.Progressions` transfers the ordinary limit to progressions via
  [BitwiseVisits](../CollatzDeltaOneBitwiseVisits/CollatzDeltaOne/BitwiseVisits/Spine/Progressions.lean).
  Its [attribution](../CollatzDeltaOneBitwiseVisits/THIRD_PARTY/BitwiseAP.txt)
  describes the adaptation of Rahil Banthia's proof.
* `Transfer` uses the project's [r7 modules](../CollatzDeltaOne/CollatzDeltaOne/StrongestBound/Unconditional/Spine)
  and takes an interval estimate as an explicit input to `of_interval`.
* `Spine.Interval` discharges that input using the unrounded component of
  [fast_count](https://github.com/anotb/collatz-density-local/blob/4054f88bfe7775b873b2da95805eb8a397bfb1f9/IntervalSolution.lean).
  It drops the two deadlines while preserving the eventual hit.
  This is the only import of `IntervalSolution`.
* `main` combines the two arguments and retains both finite cutoff
  inequalities and the Monks defect criterion.

The root lock reuses the five source revisions and the [JointCharges
adapter](../CollatzJointCharges433/README.md) at the same project commit.
The [interval prerequisites](../CollatzDeltaOneBitwiseVisits/README.txt)
cover the source and table sizes and the C and C++ generators. All proof
imports must elaborate on Lean 4.33. No 4.35 binary is used.

## Independent target

Build `+CollatzDeltaOne.StrongestBound.Unconditional.Native:leanArts` from
`Native433`. The theorem `CollatzDeltaOne.StrongestBound.Unconditional.Native.main`
combines the same progression result with the project's
[NarrowBound](../CollatzDeltaOne/CollatzDeltaOne/PrimeTransfer/Prices/NarrowDensity.lean).
It includes the strict lower bound 1 / 10^(10^59713633576152076177),
a strict gain over ChainBound, and the Monks defect criterion. This target
does not load the interval package or verify the 38053 estimate.

Both configurations select their project modules explicitly. The r7
[work check](https://github.com/randogelist/test/actions/runs/53102054059/job/164437141043)
was for a separate package at `747e4366f31779dedcd0a43d7d8f7713a0901d07`.
Neither r8 target inherits that result. Each requires its own native receipt.
The criterion concerns when the density equals one. It leaves the vanishing
of the defect open.
