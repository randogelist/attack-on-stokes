# Erdős 687 — D111 finite Fourier core precompile

The full D111 cross-prime expansion source did not compile as a whole.
Observed failures are localized to:
- image-membership equivalence at D111Operator.lean:67;
- local square/product normalization at :83;
- classical decidability for filtered finite sums at :103 and :105;
- the filtered-sum reindexing proof at :153.

Do not mark the full D111 expansion compiled.

This narrowed cache target contains only the initial source section whose
declarations had no reported diagnostics in the failed full build:
- d111LocalFourierSum
- d111SignedImage
- d111_count_extensions
- d111SignedFactor
- d111_signed_product_expand

The copied proof bodies are unchanged. The module is
`D111Core.lean`, registered as the Lake library `D111Core`.
Target: `+D111Core:leanArts`.

Toolchain: Lean 4.33.0.
Mathlib: db584cd6d46c92f209a44c0f1c829460d327499d.

This is a narrower precompile of finite local Fourier operators only.
It does not contain or prove `d111_cross_prime_moment_expand`, and does
not discharge the D100 uniform resonant-frequency estimate.

A fresh immutable request is required. No local Lean/Lake/kernel execution.
