CollatzDeltaOne.BitwiseVisits   •   Lean 4.33.0   •   r4

Primary target
  +CollatzDeltaOne.BitwiseVisits.main:leanArts

Use the repository package Local_bin/CollatzDeltaOneBitwiseVisits at
its immutable source commit. The entry file is unchanged from r1.
The declaration CollatzDeltaOne.BitwiseVisits.main takes no mathematical
hypotheses. Its conclusion includes a common natural density on all
fixed progressions and the bound 3 / 2^38053 ≤ δ. The separate centered
corollary still requires CenteredLaw. There is no density-one claim.

The root and Native433 both use the same local NativeMathlib433 library,
selected by the source commit. This configuration supersedes the earlier
PreLean text for build and dependency instructions.

Revision 4

Both r3 jobs were cancelled before a normal build. A cache probe can
report a missing IntervalSolution while source staging is still pending.
Read the native build phase and its exit code before drawing conclusions.

The shared progression sources use Lean 4.33 conditional lemmas. The
interval adapter applies the project's guarded changes to 66 Foundation
files and translates conditional names in the staged proof sources. It
imports a local copy of the prefix-free predicate and checks each source
and proposal marker against the locked revision before use. The original
Git checkouts stay unchanged. See THIRD_PARTY/CHANGES.txt for provenance.

Progression argument

Spine.Progressions identifies the inclusive count with the project's
Predecessor 1 count at n + 1 and uses CollatzDeltaOne.prefix_limit.
BitwiseAP proves sublinear discrepancy for each fixed residue class.
Division by the modulus and comparison with the ordinary average give
the same limit. The prefix library selects 62 named project modules.
BitwiseAP uses 19 adapted coupling and density modules. The 142 older
R7Descent modules are retained for the optional Criterion target.

Independent intermediate check

  Package    Local_bin/CollatzDeltaOneBitwiseVisits/Native433
  Target     +CollatzDeltaOne.BitwiseVisits.Transfer:leanArts

This checks the shared project and progression sources without the
interval proof. It includes ordinary_and_AP and transfer. Only transfer
needs the explicit interval estimate. A pass here does not verify main.

See BuildTimings.md for the two arithmetic optimizations, the 28-module
rebuild comparison and separate cache replay timings on Leaner-01.

Full interval proof

The root lock names five immutable Git inputs to Proofs433. The adapter
uses Lake's source materialization for missing inputs and reads the
native slot's matching private checkouts when available. It does not
load those repositories' package configurations or compiled imports.
The upstream source release was written for 4.35.0-rc2. Each proof
module in the imported closure must elaborate again under 4.33.0.
The adapter registers 13,185 distinct source modules, without the
IntervalChallenge template. Its libraries share a single build directory.

The scripts stage tracked Lean and generator sources in the private
workspace. Only packet-dependent libraries request the integer tables.
The recipes use the pinned C11 and C++17 generators and Prices.cpp,
a decoder for the dyadic weights. No Python producer or explicit digest
calculation is invoked. The recipes check the input layout, dimensions,
byte counts and stream length. They do not certify byte identity with
upstream digests. The generated integers are untrusted proposals. The
original Lean proofs must verify the inequalities on the actual inputs.

A cold build requires Git access to the locked repositories, C11 and
C++17 compilers and native ext4 space for approximately 12 GB of source,
34.3 GB of proposals, Git history, temporary files and Lean objects.
The upstream 18-trit computation alone needs about 10 GB of memory.
The normal native job timeout applies. No service changes, cache deletion,
privileged steps or alternate toolchain installations are requested.

Evidence

STATIC_CHECKS.txt records the source graph and exact integer tests in
checks/Static.mjs. They do not establish Lean elaboration. The result
of each native request applies only to its own target and source.
See THIRD_PARTY for notices and descriptions of the adaptations.
