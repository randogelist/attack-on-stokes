# Fresh-compiler build contract

## Scope

Build the exact conditional ZETA7 receiver from a clean full-repository
checkout and a fresh Lean 4.33.0 toolchain. The build compiles the imported
Mathlib source modules directly from the vendored source tree. It does not
use the upstream NativeMathlib433 artifact-restoration package or a remote
Mathlib package.

This is not a Mathlib-free proof. The actual Riemann zeta value, real
irrationality interface, Bernoulli moments, rational polynomial algebra,
matrix determinants and real-analysis lemmas are still provided by Mathlib.
They are resolved through the pinned source tree.

## Source layout and pins

The full attack-on-stokes repository is required:

- selfcontained zeta 7/
- selfcontained zeta 7/native-foundation/
- LeanCutout/NativeMathlib/MMSMFoundation/
- LeanCutout/NativeMathlib/Mathlib433/SOURCE_PINS.json

The package-local native-foundation Lake package exposes the Mathlib,
Aesop, Batteries, ImportGraph, LeanSearchClient, Plausible, ProofWidgets
and Qq namespaces from MMSMFoundation. Its own Lake manifest has no Git
package dependencies and its Lake configuration deliberately omits
restoreAllArtifacts. The package's source directory is the checked-in
MMSMFoundation tree.

The pinned inputs are:

- Lean: leanprover/lean4:v4.33.0
- Mathlib source revision recorded in SOURCE_PINS.json:
  db584cd6d46c92f209a44c0f1c829460d327499d

The 18 direct Mathlib imports in the copied proof closure were checked
against the MMSMFoundation/Mathlib source tree. Transitive elaboration and
compilation are left to the fresh compiler.

## Cold build

From a clean full-repository checkout with Git, Python 3, elan and Lake
available, run:

```bash
cd "selfcontained zeta 7"
./fresh-build.sh
```

The script:

1. checks that the package and native-foundation use the same pinned
   toolchain;
2. checks the vendored source root, empty native-foundation package lock,
   absence of restoreAllArtifacts, pinned Mathlib source revision, and all
   direct Mathlib source imports;
3. refuses to clean, overwrite, or reuse existing package/dependency
   .lake/build outputs;
4. installs the exact Lean toolchain through elan if it is not installed;
5. removes inherited LEAN_PATH and builds
   +SelfContainedZeta7:leanArts.

No remote Mathlib package, remote Mathlib cache, Netcup, Docker,
GitHub-hosted Lean, or assistant-local Lean execution is part of this
route. It is designed for the native Debian WSL2 Leaner environment on E:.

## Evidence boundary

A successful cold build would establish that the copied receiver compiles
from the pinned source tree without prior compiled Mathlib artifacts. It
would not prove RE-01, RE-02, RE-03 or RE-04. The resulting theorem
remains unconditional only relative to those four explicit research
inputs.
