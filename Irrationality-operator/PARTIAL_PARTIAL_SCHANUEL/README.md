# PARTIAL_PARTIAL_SCHANUEL

Status: A-Tierable-potential; PRELEAN not yet admissible.
Parent anchor: FDSP2_HYPERTRANSCENDENCE_GERMS.
Target source: Statement_uncompiled.lean.
Canonical hierarchy: ../PARTIAL_SCHANUEL/SCHANUEL_HIERARCHY.md.

## Exact target

For fixed admissible FDSP2 data and positive rho, lambda, find a countable exceptional set E contained in D_rho such that every finite paired family {f_k(s), exp(f_k(s)) : k in I} is algebraically independent over Q for every s outside E. Equivalently, its transcendence degree is exactly 2|I|.

## Current conditional source

Statement_uncompiled.lean defines PairedGermIndependenceProvider (PP-B1), PairedNumericalSpecializationProvider (PP-B2–B5), PartialPartialSchanuelConclusion, and a conditional PARTIAL_PARTIAL_SCHANUEL assembly theorem.

The providers are explicit Prop-valued arguments. This is not an unconditional proof and is not yet a Lake target or native-compiled source.

## Critical missing theorem

The existing FDSP2_HYPERTRANSCENDENCE_GERMS anchor establishes independence of the FDSP2 jet/ordinary germ family. It gives the selected branch-value germs, but does not state independence of their exponentials jointly with those branch values.

Thus PP-B1 is genuinely additional. The existing numerical specialization provider in PARTIAL_SCHANUEL assumes paired germ independence and does not prove it.

## Admission gate

PRELEAN ADMISSIBLE requires a complete derivation of paired functional independence (or a rigorously weaker paired family target), a proved transfer to D_rho, a countable family of rational polynomial tests and one countable exceptional set, a fully explicit finite numerical specialization theorem, and exact pinned Mathlib API inspection.

Until these are met, retain A-Tierable-potential only. Do not issue !=!.