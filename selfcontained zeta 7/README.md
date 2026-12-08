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

The only external package is the same pinned NativeMathlib433 source
dependency as the parent package. Lean toolchain is 4.33.0.

The requested folder name contains spaces. The CI package-path validator
does not allow spaces, so the repository provides a root symlink named
selfcontained-zeta-7 pointing to this exact folder. Use the symlink alias
as the package field in the scheduler request. The package target is
+SelfContainedZeta7:leanArts.

A native work pass verifies source compilation only. It does not prove
RE-01 through RE-04 or unconditional irrationality of zeta(7).
