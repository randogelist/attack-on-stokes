# Self-contained ZETA7

This folder packages the transitive Lean source needed by the actual B11
receiver and exposes the Strong Conditional Closure theorem relative to
four explicit research inputs RE-01 through RE-04.

The Zeta7Spine subfolder contains the 13-module copied dependency closure.
The package root is SelfContainedZeta7.lean. The four RE structures and the
strongConditionalClosure theorem are in
SelfContainedZeta7/StrongConditionalClosure.lean.

RE-01: weighted Kummer-Hankel finite-difference Smith control for the
actual degree-six-weighted Bernoulli moments, with ordinary residue-class
hypotheses explicit.

RE-02: transfer of those local Smith bounds to the actual full harmonic
pole-pencil denominator.

RE-03: exact cofinal aggregate recovery for the actual canonical
denominator split, including filter, moving-prime and exceptional-class
contributions in one defect and one exact B11 readout.

RE-04: actual-zeta positivity and the arbitrary-slack analytic energy
provider required by B11. It remains explicit because the current receiver
does not derive that bound from its older fixed-loss endpoint.

There are no global Lean axioms, sorry, or admit declarations in the new
wrapper. The four RE inputs are explicit theorem parameters, and are not
proved by this package.

## Native source dependency

The package uses its package-local native-foundation Lake package. That
package has an empty dependency lock and no artifact-restoration setting.
Its Mathlib, tactic, and support libraries read source from the repository's
pinned Lean source tree at LeanCutout/NativeMathlib/MMSMFoundation. The
upstream Mathlib source revision is recorded in
LeanCutout/NativeMathlib/Mathlib433/SOURCE_PINS.json.

The required direct Mathlib modules are checked into that source tree. A
fresh build compiles the imported module closure from source without relying
on an existing Mathlib .olean cache or downloading a remote Mathlib package.

This is source-native, not Mathlib-free: the theorem still uses Mathlib's
real analysis, polynomial, Bernoulli, determinant and Riemann-zeta
definitions. The full attack-on-stokes repository checkout is required;
copying this folder alone is insufficient because the pinned source tree
lives at repository level.

See FRESH_COMPILER.md and run ./fresh-build.sh from a clean full-repository
checkout to enforce the cold-build preconditions.

## Scheduler package path

The requested folder name contains spaces. The CI package-path validator
does not allow spaces, so the repository provides a root symlink named
selfcontained-zeta-7 pointing to this exact folder. Use the symlink alias
as the package field in an immutable scheduler request. The package target
is +SelfContainedZeta7:leanArts.

A native work pass verifies source compilation only. It does not prove
RE-01 through RE-04 or unconditional irrationality of zeta(7).


## B-Tier derivation

The refined Kummer–spectral conditional proof architecture is documented in
[RE_ZETA7_KUMMER_SPECTRAL_CLOSURE_B-Tier.txt](RE_ZETA7_KUMMER_SPECTRAL_CLOSURE_B-Tier.txt).
It is a separate route from the mixed AHVRPNT/GP/HVR Hankel-root derivation.
The document records the four RE inputs, the B11–B13 deduction, the
non-circularity checks, and the still-open RE-01 → RE-02 → RE-03 dependency.
