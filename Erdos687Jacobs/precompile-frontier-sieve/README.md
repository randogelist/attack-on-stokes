# Erdős 687 — FrontierPrime finite Selberg operator precompile

Purpose: compile the existing project-native module
`FrontierPrime.Spine.Sieve` on Leaner-01 as an isolated cache producer.

Exact source:
- `FRONTIER_PRIME/FRONTIER_PRIME/Spine/Sieve.lean`
- Imports only `Mathlib`.
- Lean toolchain: 4.33.0.
- Mathlib revision: `db584cd6d46c92f209a44c0f1c829460d327499d`.

Native declarations:
- `FrontierPrime.sieveWeight_sq`
- `FrontierPrime.sieve_hits_le`
- `FrontierPrime.sieve_square_sum`
- `FrontierPrime.abs_sieveForm_le_sieveError`
- `FrontierPrime.sieveError_le_of_majorants`
- `FrontierPrime.selberg_upper_bound`
- `FrontierPrime.SieveCertificate.card_le`

Relevance to Erdős 687:
This is the generic finite quadratic-form and signed-error-budget layer.
It is an algebraic donor for the D94/D95 receiver, not a proof of the
uniform survivor-conditioned pair moments or D100 prime-remainder bound.
The donor's pair-moment hypotheses must be instantiated by the Erdős
residue-incidence model and proved separately.

Isolation:
The selected root imports only Mathlib, so this harness deliberately avoids
the full FRONTIER_PRIME Lake graph and its AttackOnPrimes/TheEndOfRH path
dependencies. It does not modify Erdos687Jacobs' package graph.

No local Lean/Lake/kernel execution. A successful native build is required
before claiming reusable .olean imports.
