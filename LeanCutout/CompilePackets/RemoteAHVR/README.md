# AHVR factorial product lower bound

Selector `AHVR01` checks `SemiNativeGRH.factorialProductLower`. For each integer `j >= 3`, put `M = j!` and `beta = 1/2 + 1/(2j)`. There is a nonnegative constant `K` such that for every integer cutoff `N >= 1` the logarithm of the finite cyclotomic product is at least

```text
(N^2 - 1) / (2 * phi(M)) - K * N^(1 + beta)
```

Here phi is Euler's totient function.

The theorem uses the compact primitive-character zero-line proof as its arithmetic input. The upstream release checks this bound as one of its three final typed examples. The earlier Dirichlet GRH entry already covers the corresponding open-strip zero conclusion.

## Build and evidence

From this packet directory, run `lake build +RemoteAHVRChecks` with Lean 4.33.0. The selector checks the full type and prints the axioms of the owner theorem. The Lake manifest pins Mathlib to `db584cd6d46c92f209a44c0f1c829460d327499d`. The sibling AHVRPNT package supplies its pinned compact, HVR and explicit-formula sources.

The source inventory covers 856 imported project modules. The existing cutout supplies 830. The `upstream` directory adds 21 release overlay modules and five baseline modules from the source pins shipped with the release. The Lean source hashes match their upstream bytes. [Source pins](sources.json) and [Endpoint register](endpoints.json)

The Windows receipt from November 27, 2026 records 40 reused stages, two freshly compiled stages and a fresh type and axiom audit. Its SHA-256 is `005c426a15db92a310c0504ec40296700cf546c0976da55939dc570d2ed612dd`. The release archive is Git blob `379c485abdd6e61d763923c6071e9f9363a5c09c` on the default branch. [Upstream release](https://github.com/randogelist/AHVRPNT/tree/b6290a8cedb69f9bb6aa27a824e7b10eca322d89)
