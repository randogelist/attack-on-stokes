# Static continuation during conditional work check

Classification: PREPARED_UNCOMPILED_NATIVE_CANDIDATES_ONLY

The exact submitted conditional source remains
b6ca0bb57673700a91ad31010bd0844becbf8f6d.
Request: universal-prime-monster-conditional-b6ca0bb5-e01-r1.
Worker: leaner-e-01.
No new request, compiler observation, polling or evidence promotion.

## Additional source identification

E23 — FiniteField.sum_pow_lt_card_sub_one
https://github.com/randogelist/attack-on-stokes/blob/b6ca0bb57673700a91ad31010bd0844becbf8f6d/LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/FieldTheory/Finite/Basic.lean#L311
Exact pinned source directly supplies AX01, including k=0.

E24 — Polynomial.natDegree_prod; Finset.prod_ne_zero_iff;
Finset.card_erase_of_mem; ZMod.natCast_eq_zero_iff
AX03 uses an unnormalized fibre indicator, no rational functions.
The fibre is nonempty and proper, so its cardinality casts nonzero.

E25 — Polynomial.natDegree_X_pow_sub_C;
Polynomial.card_le_degree_of_subset_roots
AX07 derives the upper image count from roots of X^m-1 and the lower
count from AX04 applied to X^d. This uses AX04 only in the forward
direction, with no cycle or target-equivalent premise.

E26 — Nat.find_spec, Nat.find_min, Circuit.degree_le
Balanced powers are built by induction on a depth budget and minimality
follows from the generic degree bound and the least power-of-two budget.

Four separate candidate modules and NativeCandidate_uncompiled.lean
are now prepared for later verification. The existing conditional root,
its source imports, and exact work-check module are not changed. The new
files are not in that work-check's import closure. Their mathematical
derivations are source candidates only; Lean elaboration, exact API
compatibility and proof discharge are not established. The original
theorem's model and prime hypothesis are unchanged.
