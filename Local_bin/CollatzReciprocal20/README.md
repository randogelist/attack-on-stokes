# Collatz reciprocal summability at exponent 20

## HistogramBound work check

The first target is `+CollatzReciprocal20.Spine.BXM28:leanArts` on Leaner-03.
This is source for a native work check. No compiler result is assumed.

* `Core` contains the short orbit definitions and parity lift shared with the downstream argument.
* `Word` expands the reversed parity word as an integer numerator and reindexes one full period by words and starting classes.
* `OffsetTransport` converts each of the two cell counts. The map on residues is v ↦ 2^t v + 3^h modulo 3^(h+1).
* `BXM28` gives the exact identity `offsetVariation_eq`, an equivalence with the dyadic test and the implication `histogram_of_bxm28` from the single exponent 100011.

BXM (28) is a statement about words alone. It still needs its decay proof. No global axiom supplies the estimate.
The original proposition in `Spine/Statement.lean` is unchanged. The separate downstream module `CollatzReciprocal20.main` contains the candidate reduction to reciprocal summability. It is outside this focused check.

The paper argument in `Paper/BXM_r5.txt` and `Paper/Derivation.md` is distinct from the Lean work. The original source snapshot is 0b2bd13272930c8a9881577f92f08287b3b83b9f. The support files were copied from Local_bin/Collatz/EndpointLimits. Use Lean 4.33.0 and the repository NativeMathlib433 foundation specified by the manifest. Workflow reference d6e45427d42404ef1dc0b6e3962c917522965e30.

## From primitive decay to the histogram

The extended target is `+CollatzReciprocal20.HistogramBound.main:leanArts`.
The original histogram module needed an explicit natural cast and membership proofs at the two filtered counts. This revision includes those fixes.

The extended target is conditional on `ReducedStep 100014`, a one-step bound for actual character sums. The alternative `PrimitiveBound 100014` is the denominator-cleared form of (29) for the suffixes. Neither is asserted as an axiom.

| File | Role |
| --- | --- |
| Decay | Counting within residue classes, predictable scan bound, strong induction |
| OffsetMoment | Numerator injectivity, exact first moment, and untruncated prefix energy |
| WordSplit, Law | Concatenation and exact convolution on a fixed ternary ring |
| Projection, Parseval | Primitive projection and the counting-measure Fourier norm |
| Binomial, BadSlice | Discarded mass for high total or low suffix count |
| GoodSlice | Pointwise suffix control and prefix energy |
| Primitive, Reduced | Remove the ambient factor in the character and iterate a one-step bound |
| Slices, FromPrimitive | Sum the two count indices and absorb three powers |
| HistogramBound/main | Specialized implications at exponent 100014 |

The concrete cancellation estimate on primitive frequencies remains open in Lean.
A compilation of these implications would still leave that mathematical input to supply.

## From the pair scan to primitive decay

The same focused target now includes Pair, Block and Scan. Its strongest
candidate is `histogram_of_pair_scarcity`. The finite scan has pair probabilities
1/4, 1/2, 1/4. It records a hit when the sum of the three contracted weights
is at most a fixed θ < 1. The input says that for each fixed M the probability
of fewer than M hits tends to zero uniformly in the primitive frequency.
The input is still open. No rate of convergence is used.
