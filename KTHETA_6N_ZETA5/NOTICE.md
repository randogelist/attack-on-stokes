# Sources and scope

The fixed determinant and signed profile come from the project's KΘ
sources. The 4.33 source graph was selected from KTHETA_HIGH_MO_DIRECT_R2_FIX5.
The explicit potential comparison and associated supporting lemmas were
selected from the later KTHETA_HVR_PNT_EXPERIMENTAL_RC1_FIX14 source graph.
They are candidates for the 4.33 toolchain and require new work checks.
All earlier file-level build notes describe their original packages only.

## Changes for this package

Local imports have been scoped to KTheta6N.Spine. Unrelated paths from
the potential comparison have been pruned, with common definitions taken
from the 4.33 graph. Standalone historical display commands were omitted.
The signed multiplier, determinant size, Bernoulli convention, thresholds
and all three ranges of prime exponents are kept. No prior receipt is
attributed to this package.

## Third-party code

Apery_* modules and the adaptations credited in the file headers are
derived from the contributors to [mo271/Zeta5](https://github.com/mo271/Zeta5/tree/7fe736760f4b96bfdb4334b68e3b3124ecbe10b0),
under the Apache License 2.0. They supply shared polynomial, valuation,
weight, and integral lemmas. The upstream irrationality theorem and the
upstream estimate for its own determinant are not used in the proof.

PNTA_* modules are derived from the contributors to
[mo271/PrimeNumberTheoremAnd](https://github.com/mo271/PrimeNumberTheoremAnd/tree/04d81b2a68ea3548b9990813fdc463c78511f412),
under the Apache License 2.0. The earlier KΘ bundle removed Architect
blueprint metadata, retained the lemma syntax import and flattened the
local module names. This package scopes those imports to its namespace.
The Chebyshev prime number theorem is used for the prime sums.

See [LICENSE-Apache-2.0.txt](LICENSE-Apache-2.0.txt) and the original
source attributions in the files. Mathlib and Batteries are referenced
through the repository's existing NativeMathlib433 dependency.
