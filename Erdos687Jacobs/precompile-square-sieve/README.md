# Erdős 687 square-sieve precompile harness

Purpose: compile the exact project-native source closure rooted at
`AttackOnCollatz.SieveCRT` on Leaner-01.

The six source files under `AttackOnCollatz/` are copied byte-for-byte
from the project donor:
- Definitions
- Inputs
- FiniteReindex
- FiniteSquareSieve
- SieveEnergy
- SieveCRT

The package exposes them through the Lake library
`AttackOnCollatz`, with package root `AttackOnCollatz.lean` importing
`AttackOnCollatz.SieveCRT`. The requested target is therefore
`+AttackOnCollatz:leanArts`, not the separate cache-label module.
This corrects the previous failure where the root module could not resolve
the AttackOnCollatz source prefix because those files were not registered
as a Lake library.

Toolchain: Lean 4.33.0.
Mathlib: exact upstream revision db584cd6d46c92f209a44c0f1c829460d327499d.

This is a cache-producer workspace only. It does not modify the main
Erdos687Jacobs Lake graph or theorem target. No local Lean/Lake/kernel
execution was performed.
