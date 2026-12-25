# Erdős 687 square-sieve precompile harness

Purpose: compile the exact project-native source closure rooted at
`AttackOnCollatz.SieveCRT` on the authorized native Leaner-01 worker.

The six source files under `AttackOnCollatz/` are copied byte-for-byte
from the project donor:
- Definitions
- Inputs
- FiniteReindex
- FiniteSquareSieve
- SieveEnergy
- SieveCRT

The explicit root module `Erdos687SquareSieveCache.lean` imports
`AttackOnCollatz.SieveCRT`. The library root now matches the Lake library
name. This corrects the previous `unknown module Erdos687SquareSieveCache`
cache-probe failure.

The harness uses Lean 4.33.0 and the exact upstream Mathlib revision
db584cd6d46c92f209a44c0f1c829460d327499d. The source modules retain their
original module names and declarations. A successful native build is
required before claiming reusable compiled imports.

This is a cache-producer workspace only. It does not change the
Erdos687Jacobs package graph or the mathematical theorem target.
No local Lean/Lake/kernel execution was performed. A fresh immutable
request is required for this source revision.
