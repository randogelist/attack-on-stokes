# Erdős 687 SplitWeights native precompile harness

Purpose: compile the exact native SplitWeights Gram/weight modules used as
the D94 specialization, without building the full FRONTIER_PRIME package.

Lean toolchain: v4.33.0.
Root module: FRONTIER_PRIME.SplitWeights.Gram.
Source directory: ../../FRONTIER_PRIME.

The root's direct imports are SplitWeights.Arithmetic,
SplitWeights.Inversion and TripleWeights.Gram. Their transitive closure
reaches the finite TripleWeights and Spine modules plus DedekindRH.Statement
from TheEndOfRH. This harness therefore requires NativeMathlib433 and
TheEndOfRH, but deliberately does not require AttackOnPrimes or build
unrelated FRONTIER_PRIME roots.

This is a cache-producer package only. It does not import these modules
into Erdos687Jacobs or certify D94/D102. A successful build establishes
only that the existing donor modules compile under their native dependency
graph and that their .olean artifacts are available in the Leaner cache.

No local Lean/Lake/kernel execution. Submit only through the authorized
native E-worker route. The target is +Erdos687SplitWeightsCache:leanArts.
