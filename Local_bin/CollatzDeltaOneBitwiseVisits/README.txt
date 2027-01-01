CollatzDeltaOne.BitwiseVisits   •   CI repair r2   •   1 January 2027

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

The full target pins Lean 4.35.0-rc2. lake-manifest.json specifies Mathlib,
CollatzFoundation, CollatzInterval and their dependencies. R7Descent carries
the 142 progression and criterion sources with renamed module paths.
The 91-file progression subset, Apache 2.0 notices, and matching
foundation manifest come from StrongestBound Unconditional PreLean r7.
The other 51 modules come from the same upstream revision. The
declaration namespaces are unchanged. Retain one copy of each,
without simultaneously importing the original Level.Descent tree.
The third-party license, NOTICE and change summary are in THIRD_PARTY.

Full target prerequisites

The r1 worker stopped before elaboration. The native installation lacked
/opt/lean/toolchains/lean-4.35.0-rc2-linux/bin/lake.
The full target needs that installation and compatible warm Mathlib.
The manifest now pins CollatzInterval, which supplies IntervalSolution.
Neither challenge template is imported. The r1 B-Tier text records
the original dependency layout. This section supersedes it for r2.

The upstream WideCertificates library declares a widePackets prerequisite
that calls a Python generator. A dependency pin alone cannot suppress it.
Keep the full target on hold until an authorized native path can reuse
the matching compiled interval proof and dependencies without invoking
that generator. Do not mix the 4.33 and 4.35 artifacts.

Independent check on Lean 4.33.0

Use the Native433 subdirectory as a separate Lake package inside
attack-on-stokes. It refers to the repository's NativeMathlib433 and
selects only +CollatzDeltaOne.BitwiseVisits.Spine.Core:leanArts and its
six local imports from the same sources. The build directory is separate.
This intermediate check leaves the interval and progression inputs explicit.
It cannot establish the primary theorem.

Static checks

checks/Static.mjs checks the internal import graph, source markers,
pinned shared versions and exact integer inequalities. Its transcript
is STATIC_CHECKS.txt. The earlier finite search is included as
checks/CollatzDeltaOne_BitwiseVisits_Checks.mjs. Its results are
arithmetic evidence only. None of the Lean files executes either script.
The static transcript contains no worker results.
