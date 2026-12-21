# QQRH export record counts

## Current optimization runs

Leaner 2 checks the changed proof with `qqrhReduce`. After a successful
check, Leaner 1 measures just `QQRHPrimeRootArithmetic.Compact.partAB`
with `qqrhERC` at that same source revision. Both use the pinned native
Lean 4.33.0 toolchain. The mathematical dependencies must restore offline.
An outer action probe can return 3 even when all proof imports are cached.

From [r23](https://github.com/randogelist/test/actions/runs/50722355046/job/156517378716)
the producer saves a checked read-only module with the source revision,
request, run, toolchain and printed axiom list. The consumer looks for
this module only when CI selects slot 02 as a donor. A matching
`QQRH_LEAF_RESTORED` and `QQRH_LEAF_REUSED` pair identifies the producer.
On a miss it checks only the compact module. A missing dependency stops
the job. Leaner 1 retains a private tool package for each distinct set of meter
inputs and profile mode. Lake checks compatibility on every use.
The meter compares the types of all four endpoints and checks
its counts against the pinned exporter on two small theorems.

## Cached proof check on Leaner 2

Use `qqrhReduce` to check only `QQRHCompact.lean`. It never starts the
exporter or counter. Both action targets use Lake's `buildAction`. A
`cache-probe` exit of 3 for the action means that the action must run.
It says nothing about the compiled proof imports.

* `QQRH_CACHE_RESTORE` starts the offline, no-build restore on slot 02.
* `QQRH_CACHE_HIT` confirms that the restore succeeded and that Mathlib,
  both original endpoints and the six compact imports are present.
  Missing or conflicting imports stop the job before the proof check.
* `QQRH_CHECK_LEAF` marks the start of the one-file check.
* `QQRH_REDUCE_CHECKED` follows a successful check and a nonempty output.
  Use the worker's final receipt for the outcome of the request.

## Grid scan on cached imports

[r18](https://github.com/randogelist/test/actions/runs/50718319888/job/156504586151) and
[r19](https://github.com/randogelist/test/actions/runs/50719696111/job/156508917432)
both finished on Leaner 2 with exit 0. Both jobs restored the slot-02
imports after two outer probes returned 3. Each checked only
`QQRHCompact.lean`, redirected 190 names and rebuilt one structure.
The printed theorem types and axiom report matched line for line.
`Compact.partAB` used only `propext`, `Classical.choice` and `Quot.sound`.

| Revision | Declarations examined | Scan (s) | Grid reconstruction (s) | Action (s) |
| --- | ---: | ---: | ---: | ---: |
| r18 | 23,952 | 184.728 | 23.999 | 297.66 |
| r19 | 3,509 | 7.799 | 20.996 | 103.60 |

The [r19 scanner](https://github.com/randogelist/attack-on-stokes/blob/e14b089e8e37d12e9c1b07895969115d3519581f/qqrh-erc/QQRHCompact.lean)
kept 74 of 11,459 imported modules for further examination. The scan time
includes module selection. It fell by 95.8% and the action time fell by 65.2%.

Starting from the modules that define the five grid lemmas, a pass in
import order marks modules that can depend on them. Local declarations
remain eligible. The filter keeps a module if an import edge is uncertain.
Lean’s compiled constant collector reads the type and body. A separate pass handles
projection owners, which do not appear in the constant list. Structure
constructor types are still checked for dependencies.

Action time includes restoration, elaboration and the axiom report. It
excludes checkout and the outer Lake probes. Each row is a single run.
Neither request ran the ERC counter.

## Cached partAB measurements

Each row counts one in-memory LeanExport traversal of
`QQRHPrimeRootArithmetic.Compact.partAB`. Through r13 these ran on Leaner 2.
From r20 measurements run on Leaner 1. The r8 row comes
from the operator's PowerShell preview. Proof time includes one leaf
check and its axiom report. Traversal time excludes imports and cleanup.
Timings are individual observations and vary with worker load.

| Revision | In-memory records | Saved from r8 | Leaf check or reuse (s) | Traversal (s) |
| --- | ---: | ---: | ---: | ---: |
| [r8](https://github.com/randogelist/attack-on-stokes/blob/7acb8e558631d6c8ef3a751779225a256824a511/qqrh-erc/QQRHCompact.lean) | 95,600,943 | 0 | — | 133.23 |
| [r11](https://github.com/randogelist/attack-on-stokes/blob/ec6ef9e69323cff92c431c5bc668a26ce206865d/qqrh-erc/QQRHCompact.lean) | 95,584,410 | 16,533 | 12.944 | 126.954 |
| [r12](https://github.com/randogelist/attack-on-stokes/blob/9afa3e748bcb98ff526fb923329149b781558473/qqrh-erc/QQRHCompact.lean) | 95,582,074 | 18,869 | 14.403 | 135.751 |
| [r13](https://github.com/randogelist/attack-on-stokes/blob/b03861ec1a14dd4d409ca490a123677ffd95dc3a/qqrh-erc/QQRHCompact.lean) | 95,579,817 | 21,126 | 12.529 | 136.286 |
| [r20](https://github.com/randogelist/test/actions/runs/50720926438/job/156512825950) | 94,445,611 | 1,155,332 | 150.791 | 259.129 |
| [r21](https://github.com/randogelist/test/actions/runs/50721387974/job/156514308477) | 94,446,565 | 1,154,378 | 75.896 | 285.109 |
| [r23](https://github.com/randogelist/test/actions/runs/50723003606/job/156519435094) | 94,442,868 | 1,158,075 | 0.059 | 198.703 |
| [r24](https://github.com/randogelist/test/actions/runs/50723729451/job/156521729039) | 94,443,938 | 1,157,005 | 0.085 | 110.366 |
| [r25](https://github.com/randogelist/test/actions/runs/50723968635/job/156522475169) | 94,435,237 | 1,165,706 | 0.077 | 239.496 |
| [r26](https://github.com/randogelist/test/actions/runs/50724546592/job/156524305814) | 94,404,085 | 1,196,858 | 0.241 | 1394.253 |

On 21 December 2026, the [r26 block lattice proof](https://github.com/randogelist/attack-on-stokes/commit/33c1eebe5a94ca5240da01ab495dda45c35b3df0)
saved 38,783 records relative to its r23 base and 31,152 relative to
the previous best, r25. Leaner 1 restored the exact checked leaf from
Leaner 2 and reported 1,362,374 names, 13,563 levels, 92,823,773
expressions, 204,374 declaration records and one metadata row.
The two controls agreed at 348 and 1,138. The full action took
1,901.788 s. Traversal was slower than r25. The cause is undetermined.

### Experiments after the lattice change

The [r31 proof check](https://github.com/randogelist/test/actions/runs/50726707772/job/156531196481)
found smaller local bodies in seven grid theorems. Together their
local counts fell by 53,644 nodes. Shared subterms can change that
difference in either direction when the whole theorem is measured.

The r34 candidate combines the r25 gap proof with r26's block lattice
proof and uses the r26 cost profile. It composes equality chains and
congruences inside the lattice proof and eight costly grid stages.
The grid pass performs both name redirection and simplification in
one traversal. It keeps projection owners aligned with the rebuilt
structures. The rules come from [Rewrite](../rh-red/RHRed/Rewrite.lean)
and [Fusion](../rh-red/prime-root/PrimeRootPacking/Fusion.lean).
Lean checks every replacement. The original exporter and count
controls remain in force.

The [r33 check](https://github.com/randogelist/test/actions/runs/50727564308/job/156533865235)
finished in 350.850 s, including 31.921 s for the scan and 64.791 s for
reconstruction. The largest local effect was in stdExchange_of_periods,
from 311,143 to 257,754 nodes.

The r35 experiment combines the r26 lattice construction and r25 gap
argument with the seven r31 choices. For each of those seven proofs and
the three large imported proofs below, it tries only the previously
winning substitution depth. It recomputes the original and new sizes,
keeps the original if there is no local gain, and checks every change.
The lattice block proof has no prior depth result, so it gets both trials.

| Source in the r33 check | Local nodes removed | r35 action |
| --- | ---: | --- |
| stdExchange_of_periods | 53,389 | Narrow |
| SplitPlaces.card_trivialised_of_isHigmanProjective | 10,154 | Wide |
| CMLattice.exists_formal_parameter | 6,865 | Wide |
| IntegralPlace.exists_isLatticeLevel | 1,113 | Use the r26 block proof |
| Data.cosetKernelSum_eq_fNatural | 60 | Retain original |

Those counts are local. Only a separate full-root measurement can show
how much sharing survives in a combined proof. The r34 equality experiment
remains [separately recoverable](https://github.com/randogelist/attack-on-stokes/commit/3691df161f9980e27599fab2c7a6b67f35ab0c07).

### Earlier experiments

The [r25 grid proof](https://github.com/randogelist/test/actions/runs/50723468237/job/156520887790)
saved 7,631 records over r23. It checks parity once for the common
shift and shares a separation argument across both block orders.
The r24 Gaussian experiment added 1,070 records relative to r23.
Both experiments passed on their own revision. The r26 lattice
[proof check](https://github.com/randogelist/test/actions/runs/50723968635/job/156522475078)
also passed and reached 199 redirected names.

The [r27 proof check](https://github.com/randogelist/test/actions/runs/50724299181/job/156523534165)
redirected 217 names. With the projection, line and factorial substitutions,
the scan examined 17,587 declarations in 112.296 s. Rechecking the affected
declarations took 63.437 s. These times exclude the other work in the
400.23 s action.

The [r28 proof check](https://github.com/randogelist/test/actions/runs/50724699259/job/156524803176)
passed with the same axiom list. The five proof transformations took
15.848 s in total. The scan visited 6,601 declarations in 91.138 s.
Rechecking the affected declarations took 80.916 s. The full action took
662.159 s. The original source and the checked module are bound to the
same revision for the separate one-root measurement.

The r30 experiment starts from the measured r25 proof. It uses the two
vertical edges of the fixed strip and a finite disk bound in the quadratic
twist estimate. Multiplication by a single exponential makes the two
edge bounds equal. See [Strip](../rh-red/RHRed/Strip.lean) and
[Tilt](../rh-red/RHRed/Tilt.lean). This replaces the call to the general
three-lines estimate for this application. The original theorem type and
every affected caller still pass through Lean's declaration checker.

The scan groups at most four independent dependency summaries per batch.
Only the parent task updates the graph. It then visits the completed rows
in the original depth-first order so that concurrency cannot alter names
or the order of the declaration checks. A full measurement is needed to
evaluate the proof change. Neither a scan time nor the cost attributed
to an individual declaration measures a reduction in the root count.

The r31 experiment takes r25 as its proof baseline. In the r25 grid
profile, seven reconstructed proofs were each charged over 74,000
records. The largest of those was stage 27 at 167,523. While checking the
same dependency graph, try contracting small function applications and
local bindings inside those proof bodies. Keep the original value unless
a candidate reduces its number of distinct expression nodes. The
QQRH_LOCAL_CHOICE rows identify the declarations and local costs.
These are selection heuristics. The original type and universe parameters
are preserved and each selected body is checked by Lean as before.

The r31 meter combines the expression lookup, insertion and record increment
in one state update. Each newly seen expression is counted on entry. The
recursive visits, normalization, primitive key types and per-root checks
are unchanged. Both exporter controls and the sum of all record classes
must agree before accepting a result.

The r32 proof isolates the grid count change against r25. It keeps
the r31 meter. For the clipped count g(n,y) and the indicator φ(b) of
x < b, the two progression orders give a common successor count

    g(n+1,a+1) = g(n,a+1) + φ(a−2n) = g(n,a−1) + φ(a).

Monotonicity in y bounds g(n+1,a+1) − g(n,a) between φ(a−2n)
and φ(a). The same recurrence therefore handles the two sums
and their increment. The indices k−1+m and k−1+(m+1) immediately
straddle the rank k+(m+1)−1. Applying the existing row gap to those
two indices gives both cutoffs used by the interlacing argument.

The r33 experiment uses the r25 grid proof. The five large r28 inputs
are tested individually with two bounds on substitution depth. It keeps
binder names, simplifies equality transport along reflexive proofs and
can substitute a small argument directly. Each imported theorem keeps
its original proof unless a smaller local candidate is found. The
QQRH_IMPORT_CHOICE lines report those comparisons. Only a selected
replacement can widen the graph scan. If no replacement is selected,
the r25 proof stays intact and needs no duplicate measurement.

QQRH_REDUCE_PHASES breaks down the proof action into restore, import
setup, one-file check and publication of the checked local module.
QQRH_TICK records monotonic milliseconds at command boundaries within
that check. Differences between successive timestamps can include
overlapping elaboration work. They are distinct from ERC traversal time.

Leaner 1 reused the [r23 proof](https://github.com/randogelist/test/actions/runs/50722355046/job/156517378716)
from Leaner 2. That accounts for the 59 ms leaf step. The standalone
tools took 9.275 s and the full measurement action took 280.631 s.
The count-only visitor uses a single lookup per primitive and reserves
space for the root expression table. The two exporter controls returned
348 and 1,138 records. Runtime varies with load and includes profiling at r23.

The largest r23 theorem contribution was `IntegralPlace.exists_isLatticeLevel`
at 305,160 records, followed by `stdExchange_of_periods` at 266,916.
The r26 experiment substitutes the block proof from
[Trials/LatticeLevel](../rh-red/prime-root/RHRedPrimeRoot/Trials/LatticeLevel.lean)
on the r23 baseline. The same pass checks the old type and rebuilds
affected callers for the lattice and the five grid changes. Contributions
include shared terms and do not predict the final reduction exactly.

The r27 candidate also starts from r23. It tests three substitutions
from [the prepared prime-root proof](../rh-red/prime-root/RHRedPrimeRoot/Prepared.lean)
in the same dependency scan. The projection proof counts the image of
an averaging map. The line stabilizer uses the transitive general linear
action. The row estimate uses a one-step bound for the logarithm of a
factorial. Every substitution is checked against the source theorem and
must reach the proof. Only a new one-root measurement determines savings.

The r28 experiment works on five large theorem bodies from the r23
profile. It standardizes private binder names and contracts identity
applications, eta expansions and unused let bindings. All original types,
universe parameters and the final invocation of Part A are retained.
Lean checks each new body before its callers. The counter reports import,
type comparison, recursor indexing and per-root wall time separately.
These timings leave record accounting unchanged.

The r29 experiment starts at r25. The largest contributions local to
the QQRH package included bell_tail (8,663), slope_pair (7,846) and
separation (6,682). For u = v − (y + t) outside the window, the width
bounds give N ≤ 3|u|. Hence 4y + 2t + N ≤ 21|u| and t ≤ |u|/21.
Multiplication gives exactly the exponent inequality needed in the tail.
The concrete budget and the generic raw estimate are traversed together.
The slope and wave arguments share a single Gaussian width identity.
The final root is still the explicit Part A application to the Part B
score witness and the cofinal theorem.

The combined proof applies the cofinal implication to the Part B score
witness. The implication uses the cofinal hypothesis alone. The shared
cap supplies RH as an intermediate theorem and therefore also supplies
cofinal slopes. These runs check the compiled proof using the existing
project imports. They provide no independent certification or serialized
byte counts.

## Original two-root export

Without a comparison prefix, `qqrhERC` measures two declarations from
`QQRH_PartA.Combined` on Leaner 2. It invokes LeanExport separately for
each root with the default format 3.1.0 options.

* `QQRHPrimeRootArithmetic.PartA.partAB` concludes Mathlib's Riemann hypothesis.
* `QQRHPrimeRootArithmetic.PartA.unified` also records the generic implication,
  the Part B witness and cofinal slopes.

The proof source is [the unified build](https://github.com/randogelist/attack-on-stokes/commit/7d316c4857b7c5a8a52de1b62e7850e55833166c).
Use only with its unchanged proof and dependency trees. The controller checks
the request, checkout and native slot. The action runs freshly after cache
probes. It requires a cache-only restore of the sibling proof package.
A missing proof import stops the action. If the worker has no installed
launcher, the meter builds the pinned exporter offline in its own package.
The six files under `lean4export/` come unmodified from
[leanprover/lean4export v4.33.0](https://github.com/leanprover/lean4export/tree/15f6055e299ad5b89345e533cc2192f4cc00f659)
under the [Apache 2.0 license](lean4export/LICENSE).

The standalone resolver selects the first directory for each top-level
namespace. Part A and Part B both supply AngularMaster modules. The meter
merges split directories through symlinks in its private checkout, rejects
conflicting module files and leaves every original library unchanged.

Each ERC includes one metadata line and every subsequent NDJSON record.
The reader compares line and byte totals to a separate decompression,
resolves names, counts grouped inductive declarations individually and
checks the final theorem's type and proof references. It reports axiom names.
The two streams share dependencies, so adding their counts would double-count
shared records. The figures measure serialized output. They do not certify
a theorem or replay it in another kernel.

Each export is split into contiguous gzip parts of up to one million
lines. Four GNU wc workers count disjoint sets of parts in parallel.
The reader checks the decompressed records in their original order.
The prepared parts and count-four.sh remain together for future recounts.
Only counts, identities and diagnostics enter the job log.

## Cached comparison

On the same assigned slot, a request with prefix `qqrh-erc-opt-` selects
`compare.sh` after the cache-only restore. A miss stops the job. The only
new proof module is `QQRHReduced.lean`. It reuses the original Part B theorem
and its separate cap-based RH result to obtain cofinal slopes. Part A uses
one slope at each candidate zero on the right. The original independent
cap-to-wedge proof and its audit stay available in the baseline package.
The candidate prints the axiom set of the combined theorem once.

The comparison script first tries an offline, no-build restore of the
two standalone tools. Only exit 3 allows an offline build of those tools.
`record-sink.pl` counts at the three output sites and skips expression JSON
construction. It preserves the visitor, metadata stripping, declaration
grouping and default options. The worker checks single-root line counts
for funext and Nat.add_comm against the original tool and repeats funext.
It also compares any completed counts saved by the prior r3 request.

The four large counts are computed in memory, without producing export
files or byte sizes. The tool checks both theorem types and the generic
implication before walking their dependencies. Each traversal starts with
fresh tables and one metadata record. Only the environment and recursor
index are shared. Traversal time excludes import and teardown. Leaf time
includes Lean startup and the one combined axiom report. It is not a
full build time or a direct benchmark of the original 24-report audit.

The more specific prefix `qqrh-erc-opt-b-` checks a single alternative
leaf, `QQRHCompact.lean`. The `qqrh-erc-opt-b-ab-` prefix takes precedence
and counts only `partAB`. Other compact requests count both roots. Compare them to
the saved baseline and first variant individually. This leaf also checks
the Part B type against the original. It keeps Part A's right-strip proof
and changes the low part of the Gaussian budget. For 1 ≤ x ≤ T = exp(a),
log x ≤ 2N/3, y ≥ N and 0 < t ≤ N/63 give (log x − y)/(2t) ≤ −1/2.
Hence the derivative is nonnegative. Integrating the bound 2T f′(x)
gives at most 2T f(T) ≤ 2 exp(−N/8) and removes the wide-tail estimate
from this branch. The rest of the window uses the existing bounds.

## Proof-only run

The separate target `qqrhReduce` takes a `qqrh-reduce-` request on Leaner 2.
It requires the original cached imports, checks only `QQRHCompact.lean`
and reports the axioms of `Compact.partAB`. A cache miss stops the job. This target
does not call the measurement scripts or build any exporter.

The proof-only revision checks six possible residue and multiplier
pairs modulo 24. A kernel proof enumerates the 385 blocks covering the
full period 9240. The label table has 960 slots of five bits. The
transitions themselves are checked independently of the packing scheme.
The offset proof handles the mod-8 and mod-3 conditions for both
ends once. The repeated checks need only divisibility by 5, 7 and 11.
Only 1,440 candidate edges survive the source filter. Of these, 855 have
admissible targets, the same as in the original graph.

Only 3959, 6599, 7919 and 9239 can start a path of 28 small edges.
The admissible residues modulo 8 follow directly from the square of two
criterion applied to each prime divisor of the preceding Mersenne number.
A small edge from that set either doubles the node and adds one,
staying in the set, or leaves at most 11 further small edges.
The proof checks this implication directly. With a = primeChain 5 (n − 2),
a path of length max(28, a + 11) therefore starts with a − 1 doubling
steps. The preceding prime then divides a strictly larger prime.

`PackedJump.jump14Window` gives the exclusive bound n + max(28, a + 11).
For n ≥ 3 the bound is n + a + 11 since the chain starts 5, 31.
For n = 2 it is n + 28. Both the earlier +26 bound and the frozen
+27 bound follow. The original declarations are unchanged.

The compact file imports the needed Part B modules directly.
Its Part B import closure goes from 33 modules to 25, omitting main,
RawEndpoint, Jump, Cap, Budget, BudgetLow, BudgetHigh and Factor.
The two boundary estimates
share a single bound on log 4. Cache restoration still requires the
existing Combined build. These are structural counts, not ERC results.

## Explicit Gaussian window

The upper interval uses one unshifted wide Gaussian. For t = heatTime,
y = center, d = (v − y)/(2t) and k = t d²/4, one factor exp(k)
absorbs the derivative. The square (d − 2)² ≥ 0 gives
v/2 − a ≤ k + y/2 + t − a ≤ k − 3N/20, absorbing the tilt.
No translated Gaussian integral is required in this step.

For N ≥ 1024, log(N/256) ≤ N/256 − 1 gives
log(32N²) ≤ 21 log 2 + N/128 − 2 ≤ N/40. Consequently
(16N² + 3N + |S|) exp(−3N/20) ≤ (1 + |S|) exp(−N/8).
Integration costs at most (5/8)(3/2) = 15/16 on this error.

Let C = 8 + A(1 + |S|) with A > 0. The theorem
`PartB.Compact.budgetAt` uses every integer m ≥ max(64, √(8 log C)).
Then C exp(−m²/8) ≤ 1 and the left boundary exceeds 40⁸.
The original integer score and its cutoff at 1024 are unchanged.

`Compact.reflectCap` chooses y = 2/(Re z − 1/2). At X = exp(y)
the existing project cap for a right-strip zero implies exp(2) ≤ 2.
This single-scale contradiction supplies both the reflection branch and
the cofinal witness. The rounding proof applies the two enclosure
theorems directly at the parameters used by the frozen score.

## Single theorem target

Requests starting with `qqrh-erc-opt-b-ab-` select one in-memory count
on Leaner 1. The worker checks all four original theorem types and visits
only the combined theorem's dependencies. It rejects a second count,
an unexpected axiom, or a mismatch in the record totals. The reported
milliseconds cover the traversal alone. No large stream is serialized.

The measured theorem is `QQRHPrimeRootArithmetic.Compact.partAB`.
Its proof still applies Part A to the actual Part B score witness and
cofinal slopes. The generic bundle is retained for compatibility.
For factor 16 it suffices to show that the successor score vanishes.
The integer threshold now uses Bernoulli directly at k(k+1), giving
a factor of k+2 for k ≥ 2. At k=1 the required ratio is exactly 4.

## Rounding and dependency costs

For X = 2^(4m²), the primes through X form a proper subset of [1,X]
because 1 is missing. This leaves one index for the main term.
The aggregate rounding error is at most X = scale m / 64.
The old scale m / 32 estimate needed a separate lower bound on m.

An optional `qqrh-erc-opt-b-ab-top-` request uses the same one-root visitor.
It samples the record counter after each theorem's dependencies and again
after emission. Entries adding at least 1,000 records enter a worker-local
log. The report lists up to eight largest entries overall and up to twelve
in QQRH. Two further lists show at most 16 grid and eight upstream
entries from the same traversal. Shared records are charged to the first visit, so these numbers
depend on traversal order. Removing a proof can save fewer records.

## Variation on the logarithmic interval

Write r = √t ≥ 1 and d = (v − y)/(2t). Then
|1/2 + d| ≤ 1 + d²/2 ≤ exp((rd)²/2). Each weighted endpoint costs
at most 1. At r20 the bend coefficient was 3 and the variation bound
was 13/2. For the r23 grid baseline the coefficient is 9/4, giving
2 + (9/4)(3/2) = 43/8. The [r24 experiment](https://github.com/randogelist/attack-on-stokes/commit/73ffd6359b9a1144db62fb60d21ba96ef73bf091)
uses the quadratic exponential lower bound to test coefficient 1.
The grid experiment branches from the same r23 proof to isolate its
effect. A tighter analytical constant alone need not decrease ERC.

The low-height estimate uses the strip bounds from the box itself.
Two cached theorem bodies are specialized to this wave estimate.
Lean checks each body at its original type. The original modules
remain available, and the score still uses the Abel reduction.

## Grid proofs

The one-file check uses the five grid proofs from
`rh-red/prime-root/RHRedPrimeRoot` (GridBound, GridGap, GridFurther,
Interlace and Arrow). Their original license notices are preserved.
The substitution pass starts at the raw bound and follows dependencies
in the selected modules. It checks each new proof at the old type.
Only declarations affected by a replacement are reconstructed, including
the structure whose field type mentions the grid gap. The cap and the raw
bound refer to the same reconstructed declarations. The compact Part A,
Part B and combined statements and the score remain unchanged.
