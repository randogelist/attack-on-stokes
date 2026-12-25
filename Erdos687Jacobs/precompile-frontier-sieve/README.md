# Erdős 687 — FrontierPrime finite Selberg operator precompile

Purpose: compile the exact project-native source module
`FrontierPrime.Spine.Sieve` on Leaner-01 as an isolated cache producer.

The donor file is copied byte-for-byte into
`Erdos687FrontierSieveCache.lean`. Its declarations retain their original
namespace `FrontierPrime`; the cache module name is only the isolated root.
The source module imports Mathlib only.

Native declarations:
- `FrontierPrime.sieveWeight_sq`
- `FrontierPrime.sieve_hits_le`
- `FrontierPrime.sieve_square_sum`
- `FrontierPrime.abs_sieveForm_le_sieveError`
- `FrontierPrime.sieveError_le_of_majorants`
- `FrontierPrime.selberg_upper_bound`
- `FrontierPrime.SieveCertificate.card_le`

Toolchain: Lean 4.33.0.
Mathlib: db584cd6d46c92f209a44c0f1c829460d327499d.

This is the generic finite quadratic-form and signed-error-budget layer.
It does not prove the Erdős survivor-conditioned pair-moment estimate or
the uniform prime-remainder estimate. Those remain explicit arithmetic
obligations.

The Lake library now has a real root module matching its library name.
This corrects the previous `unknown module Erdos687FrontierSieveCache`
cache-probe failure. No local Lean/Lake/kernel execution was performed.
A fresh immutable request is required for this source revision.
