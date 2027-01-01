CollatzDeltaOne.BitwiseVisits   •   PreLean r1   •   1 January 2027

Source package. No native build result is asserted. Use the directory
containing lakefile.toml as one source root on the authorized worker.
The mathematical statement and the status of each input are indexed
in CollatzDeltaOne_BitwiseVisits_PreLean_B-TIER.txt.

Primary module and declaration
  CollatzDeltaOne.BitwiseVisits.main

The main theorem takes no mathematical hypotheses. It targets a single
density δ for eventual convergence on all fixed arithmetic progressions,
with 3 / 2^38053 ≤ δ and both strict BitwiseVisits comparisons.
The same module exposes fast, product and centered. Only centered needs
the two global shifted-clock limits in CenteredLaw.

Other selectable module targets under CollatzDeltaOne.BitwiseVisits

  Spine.Core    Mathlib only. Generic finite transfer, two clock laws
                as assumptions where relevant, and defect comparisons.
  Transfer      Adds the 91 modules for ordinary and progression limits.
                Its numerical theorem exposes IntervalBound (2^38053).
  Criterion     Adds Banthia's basin_pos and basin_one. The ordinary
                product tends to zero iff all positive starts reach 1.
                Its precise deadline version requires CenteredLaw.
  Route         Mathlib only. Original 47237 route under the explicit
                terminal and shell estimates. Projection.main is the
                declaration. Separate arithmetic lemmas for the two
                tails and the bitwise shifts are included here.

All four targets above avoid IntervalSolution. The top-level library
glob also contains the primary module. Scope any intermediate check
to the named module to avoid that additional import.

Dependency layout

The toolchain is Lean 4.35.0-rc2. lake-manifest.json specifies Mathlib,
CollatzFoundation and their dependencies. The R7Descent folder carries
the 142 progression and criterion sources with renamed module paths.
The 91-file progression subset, Apache 2.0 notices, and matching
foundation manifest come from StrongestBound Unconditional PreLean r7.
The other 51 modules come from the same upstream revision. The
declaration namespaces are unchanged. Retain one copy of each,
without simultaneously importing the original Level.Descent tree.
The third-party license, NOTICE and change summary are in THIRD_PARTY.

The primary module additionally needs an existing compatible compiled
IntervalSolution from the interval revision in Dependencies.json and
its matching proof dependencies on the native E worker's search path.
It is external to this package and its Lake manifest. Its availability
has not been verified. A clean interval build requests a Python table
generator. This package neither runs that generator nor supplies a
replacement for the proof. Neither challenge template is imported.

Static checks

checks/Static.mjs checks the internal import graph, source markers,
pinned shared versions and exact integer inequalities. Its transcript
is STATIC_CHECKS.txt. The earlier finite search is included as
checks/CollatzDeltaOne_BitwiseVisits_Checks.mjs. Its results are
arithmetic evidence only. None of the Lean files executes either script.
No worker was assigned, no compiler was run and no CI state was polled.
