# E04 native work check and source repair

The earlier request collatz-frontier-native-finite-009f3c8-e04-r1
at source 009f3c823ab0f3d91a751ad310b1a1577a73ee20 finished with exit 1
on Leaner-04, Lean 4.33.0, run 47563208312 attempt 1, job 145809043223.
[Exact job](https://github.com/randogelist/test/actions/runs/47563208312/job/145809043223).

Definitions, Inputs and Transfer built. FiniteReindex and PrefixIdentities
failed; the downstream closure did not pass. Cache-probe exit 3 was an
expected miss, not the terminal failure.

Repairs to the new source:
- FiniteReindex: specialize the product cardinality and product sum
  equalities to the actual .product expressions before rewriting.
- PrefixIdentities: give the filtered-subset proof an explicit predicate
  and finset; close the even-prefix inequality with le_rfl.
- DynamicsFinite: use the same specialized product identities in the
  later exact shift-average proof.

No target theorem type or hypothesis was changed. The new source is an
unverified repair candidate; a new request and matching diagnostics are
required. No local Lean execution, audit, hashing, or final admission.
