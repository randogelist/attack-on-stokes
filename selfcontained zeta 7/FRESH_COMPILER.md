# Fresh-compiler build contract

## Scope

Build the exact conditional ZETA7 receiver from a clean checkout and a
fresh Lean 4.33.0 toolchain. The build uses the source-vendored
NativeMathlib433 package and compiles imported modules from source. It does
not rely on an existing Mathlib .olean cache or a remote Mathlib package.

This is not a Mathlib-free proof. The actual Riemann zeta value, real
irrationality interface, Bernoulli moments, rational polynomial algebra,
matrix determinants and real-analysis lemmas are still provided by Mathlib.
They are resolved through the pinned source tree.

## Required checkout layout

The whole attack-on-stokes repository is required:

- selfcontained zeta 7/
- LeanCutout/NativeMathlib/Mathlib433/
- LeanCutout/NativeMathlib/MMSMFoundation/

The package Lake manifest points to NativeMathlib433 by a relative path.
NativeMathlib433 in turn uses MMSMFoundation as its source directory. The
NativeMathlib433 manifest has an empty package list; the required source
modules, including tactic and support namespaces, are vendored in the
repository.

The pinned inputs are:

- Lean: leanprover/lean4:v4.33.0
- Mathlib source revision recorded in NativeMathlib433/SOURCE_PINS.json:
  db584cd6d46c92f209a44c0f1c829460d327499d

The 18 direct Mathlib imports in the copied proof closure were checked
against the MMSMFoundation/Mathlib source tree. Transitive elaboration and
compilation are deliberately left to the fresh compiler.

## Cold build

From a clean full-repository checkout with Git, Python 3, elan and Lake
available, run:

```bash
cd "selfcontained zeta 7"
./fresh-build.sh
```

The script:

1. checks that the package and NativeMathlib433 use the same pinned
   toolchain;
2. checks the vendored source roots, empty NativeMathlib433 package lock,
   pinned Mathlib source revision, and every direct Mathlib import;
3. refuses to clean, overwrite, or reuse existing package/dependency
   .lake/build outputs;
4. installs the exact Lean toolchain through elan if it is not installed;
5. removes inherited LEAN_PATH and builds
   +SelfContainedZeta7:leanArts.

The command does not run Lean on GitHub-hosted infrastructure, Docker,
Netcup, or the assistant workspace. It is intended for a clean native
Debian WSL2 Leaner checkout or another explicitly authorized native host.

## Evidence boundary

A successful cold build would establish that the copied receiver can be
compiled from the pinned source tree without prior compiled Mathlib
artifacts. It would not prove RE-01, RE-02, RE-03 or RE-04. The resulting
theorem remains unconditional only relative to those four explicit
research inputs.
