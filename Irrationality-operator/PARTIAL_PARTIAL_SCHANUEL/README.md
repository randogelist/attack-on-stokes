# PARTIAL_PARTIAL_SCHANUEL — optional stronger FDSP₂ endpoint

Status: A-Tierable-potential; PRELEAN not yet admissible.  
Role: optional stronger restricted result; not required for classical SCHANUEL.  
Canonical universal target: [../SCHANUEL/README.md](../SCHANUEL/README.md).

## Exact target

For fixed admissible FDSP₂ data and positive rho, lambda, find a countable exceptional set E⊂D_rho such that every finite paired family

  {f_k(s), exp(f_k(s)) : k∈I}

is algebraically independent over Q for every s outside E. Equivalently, its transcendence degree is exactly 2|I|.

This is strictly stronger than the classical lower bound on this one structured family. It is not the universal Schanuel conjecture and is not an acceptance requirement for it.

## Current conditional source

Statement_uncompiled.lean defines PairedGermIndependenceProvider (PP-B1), PairedNumericalSpecializationProvider (PP-B2–B5), PartialPartialSchanuelConclusion, and a conditional PARTIAL_PARTIAL_SCHANUEL assembly theorem.

The providers are explicit Prop-valued arguments. This is not an unconditional proof and is not yet a Lake target or native-compiled source.

## Critical missing theorem

The existing FDSP2_HYPERTRANSCENDENCE_GERMS anchor establishes independence of the FDSP₂ jet/ordinary germ family. It gives the selected branch-value germs, but does not state independence of their exponentials jointly with those branch values.

Thus PP-B1b is genuinely additional. The existing numerical specialization provider assumes paired germ independence and does not prove it.

## Relation to classical SCHANUEL

Full paired independence on the FDSP₂ family would imply the restricted PARTIAL_SCHANUEL endpoint by selecting |I|+1 observations. It still would not imply the universal conjecture for arbitrary complex tuples.

Pairwise independence is a weaker optional endpoint and does not imply full paired independence across distinct branch indices.

## Evidence and scope

Retain the existing PP-B1_PRELEAN.md, PairwiseSpecialization.lean,
PairExponential.lean, ExpPolynomialAlgebra.lean and related work-check
history. Do not delete these modules or make them dependencies of the
classical SCHANUEL target.

No global axiom, sorry, or admit is introduced. No native verification,
bridge closure, or final certification is claimed.
