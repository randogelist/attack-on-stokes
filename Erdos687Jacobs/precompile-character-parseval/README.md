# Erdős 687 — native Dirichlet-character Parseval donor

Exact extraction from:
  sieg-und-heil/MasterPackage/ConditionalDirichletEnergy_uncompiled.lean

Declarations:
- Erdos687CharacterParseval.packet
- Erdos687CharacterParseval.characterGram
- Erdos687CharacterParseval.DIRICHLET_PACKET_PARSEVAL_COMPLEX
- Erdos687CharacterParseval.DIRICHLET_PACKET_PARSEVAL

The operator gives exact finite multiplicative-character Parseval for
a finite packet supported on distinct unit residues modulo q. This is
the native orthogonality primitive required by D137's coherent
multiplicative-character recombination. D137 still requires a separate
reduction of each CRT gcd stratum to unit residues; this module does
not prove that reduction or any large-sieve/GRH estimate.

Foundation: Lean 4.33.0 and the project's pinned NativeMathlib433
package. This harness is deliberately isolated from unrelated
SiegUndHeil/Goldbach/Langlands dependencies.

Target: +Erdos687CharacterParseval:leanArts.
No local Lean/Lake/kernel execution was performed.
