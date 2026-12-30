# Collatz reciprocal summability at exponent 20

## Leaner 03 work check

The focused target is `+CollatzReciprocal20.HistogramBound.main:leanArts`.
The original proposition in `Spine/Statement.lean` is unchanged. The separate
downstream module `CollatzReciprocal20.main` contains the candidate reduction
to reciprocal summability. It is outside this focused check.

## What remains

An arithmetic sufficient input is `FixedQuota 100014`. It bounds the
number of bit strings with fewer than 30004340 large phases by
4^⌊9r/10⌋ / (4·20^100014), uniformly for all sufficiently large ranks r
and all frequencies prime to 3. See [the integer scan](Paper/IntegerScan.md)
for the paper argument and its connection to BXM (28). This high-quota
bound is open in Lean. No additional global axiom supplies it.

The new proof candidate takes `WindowCover 30004340` as its remaining
input. For one predetermined start the words in question have a run of
L zero carries and fewer than M hits in total. The missing step is to
split these words by the history before the run, then count early exits
or apply the sparse-record bound to the first L pairs on each fixed
outside history. The candidate lemmas cover the deterministic selection
of the start, the local counting estimates and the final union bound.
They are pending a complete Leaner 03 check.

The separate `shortCount_one` proof targets zero misses for quota one from
rank 18 onwards. The candidate `first_contraction` then gives an unconditional
99/100 contraction. Further decay is needed to reach the final exponent.

## Source map

| Modules | Role |
| --- | --- |
| Core, Histogram, Precision | Dyadic lifts, integer discrepancy and the power needed in (28) |
| Word, OffsetTransport, BXM28 | Exact identity between word variation and twice the discrepancy |
| Decay, OffsetMoment | Numerator injectivity, untruncated prefix energy, scan and descent lemmas |
| WordSplit, Law | Concatenation and exact convolution on a fixed ternary ring |
| Projection, Parseval | Primitive projection and the counting-measure Fourier norm |
| Binomial, BadSlice, GoodSlice | Two discarded cases and the retained suffix calculation |
| Primitive, Reduced, Slices, FromPrimitive | Estimate (29) at power N implies (28) at power N−3 |
| Pair, Block, Scan | Two-bit character expansion and a finite contraction criterion |
| Quota, OneHit | Integer shortfall count and the deterministic first hit |
| IntegerScan, FixedQuota | Compare the character with the arithmetic test and specialize its quota |
| EarlyExit | Geometric bound on a block ending early, before conditioning on the run |
| SparseOrder, Atom, Sparse | At most one admissible count per residue and an exact bound on the number of fresh words |
| QuotaWords, QuotaState | Exact filtered cardinality on words and the state from the prefix count |
| CleanBlock, CarryStep, PathBudget | Deterministic windows, signed recurrence, support and zero-run transport |
| CarryBudget, BudgetChoice | Simultaneous integer choice of test length and block size |
| CarryRecords, CarryCongruence | Finite signed record set and decoding at fixed future counts |
| Cover | Window estimate implies the required integer quota |
| HistogramBound/main | Specialized implications at exponent 100014 and axiom queries |

[CheckScan.mjs](Paper/CheckScan.mjs) compares the histograms through depth 17
and the pair recursion with raw bit enumeration up to rank 6. These finite
checks are independent of Lean. Appendix A is in [BXM_r5.txt](Paper/BXM_r5.txt).
[Derivation.md](Paper/Derivation.md) records the downstream argument.

Support files are from Local_bin/Collatz/EndpointLimits at
0b2bd13272930c8a9881577f92f08287b3b83b9f. Use Lean 4.33.0 and the repository
NativeMathlib433 foundation specified by the manifest. Workflow reference
d6e45427d42404ef1dc0b6e3962c917522965e30.
