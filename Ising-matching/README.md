# Ising-matching

Supporting research scope only; repository-wide MMSM goal unchanged.

Source: randogelist/ISING_CRITICALITY, main, IsingCriticality/Identification.lean (pcInf).
External contracts:
- https://github.com/lefttosolve2/open-math-agents/blob/main/content/physics/problems/cubic-lattice-bond-percolation-threshold.json
- https://github.com/lefttosolve2/open-math-agents/blob/main/content/physics/problems/cubic-lattice-ising-critical-point.json

Both external entries use certified rational enclosures, not fixed Lean statements.
The prescribed statements/<id>.lean and proofs/<id>.lean paths returned 404.
The local adapters are proposed specifications, not upstream declarations.

Plan:
1. Preserve the general real-q critical infimum.
2. Slice at (d,q)=(3,1) and (3,2).
3. Identify the first slice with independent Bernoulli bond percolation.
4. Identify the second with plus-boundary Ising magnetization via Edwards–Sokal and K=-log(1-p)/2.
5. Prove physical bounds or exact values against the external contracts.

No compilation authorized or performed. No external submission. No provider pin change.
