# Further RH-RED disc reductions

Pre-Lean source for three additional comparisons. The archive has two
paths relative to the
[reference checkout](https://github.com/randogelist/attack-on-stokes/tree/91df45dd09b8aa5275f503f3607a75d846cd2378).
Lean 4.33.0 and all library paths are inherited from that checkout.

* `rh-red/prime-root-disc-next/` contains variants E, F and G.
* `rh-red/prime-root-disc/RHRedPrimeRootDisc/Spine/Peak.lean` corrects
  the shared disc-mass proof. This is the only file replacing an existing
  file of the reference checkout. The correction keeps the same statement.

The [E-02 build](https://github.com/randogelist/test/actions/runs/50668211007/job/156346146963)
of the original disc package stopped in Peak.lean at the equal endpoints
of a finite interval. The revised proof rewrites the interval to the empty
finset and the sum to zero before proving nonnegativity. The correction
and E–G still require a native check. No ERC measurement is included.

## E uses the original modulus

The field `P.dvd_N₀` gives 18480 ∣ P.N₀. Consequently 4 and 210 divide
M = P.N₀ P.d. For this choice of M, the disc estimate already applies to
q = M^k, and the same q supports the predecessor bound. This removes
the branch for 210 ∤ M, its change from A to 5A and its projection back
to the original congruence. It also removes the proof of U ≤ W^A.
The theorem `root_window` covers every U ≥ W. It is specialized to
bases divisible by both 4 and 210. The general-base theorem remains in C.

In `Spine/Mass.lean`, one estimate for sufficiently large y suffices.

$$
(\log y)^{A+1} \le y^{1/16}/32.
$$

Put z = y^(15/16). For 1 < q ≤ (log y)^A this implies q² ≤ y and
z log y ≤ y/(32q). In the absence of a prime root, every prime in the
residue class on the interval belongs to the image of the prime successor
map on primes ≤ y/q. A predecessor r dividing q is at most q ≤ y/q.
For any other predecessor, rq divides p−1.

Chebyshev's bound gives π(y/q) log z ≤ (log 4)y/q + z log z.
Higher powers contribute at most 2√y log y. Bound both remainders with
the same estimate on z log y. The resulting unnormalized coefficient is

$$
\frac{16}{15}\left(\frac75+\frac1{32}\right)+\frac2{32}
=\frac{1907}{1200}<\frac85.
$$

Since φ(q)/q ≤ 8/35, the normalized mass under the no-root assumption
is at most (64/175)y. The disc supplies an initial segment of mass
strictly above (2/5)y = (70/175)y. The margin is (6/175)y. This proof
uses the coefficient interval directly. It avoids the progression
functions psiAP and thetaAP and the subtraction of four prefix sums.

`Radial.lean` injects the new data proof before the original fold.
It checks for the designated root window, mass extraction and disc
lemma. Before folding it rejects both the original and the Powers
prime-window providers, including renamed theorems with the exact
original statement. The optional All module performs the corresponding
check for B, C and D while allowing the designated provider for each.
It preserves the arithmetic interface, the 350,000-node grouping limit,
and the exact analytic criterion used for C.

## F and G test proof compression

| Variant | Single-theorem selector | Change from E |
| --- | --- | --- |
| E | `RHRedDiscNext.Radial.originalBaseRH` | Reference for the new arithmetic argument |
| F | `RHRedDiscNext.arithmeticRH` | Freeze all analytic dependencies and compact the arithmetic proof |
| G | `RHRedDiscNext.wholeRH` | Allow the same compaction throughout both proofs |

F and G both start at E. The data proof, arithmetic bound and criterion
remain separate declarations with their original types. The packer
uses the project equality rewrites and congruence fusion, then contracts
constructor projections, reflexive transports and identity congruences.
It compares the redirected original value and two candidates, one of
which also expands lets and beta redexes. It uses a local distinct-node
count to reject larger values. Embedding checks the universe levels
at each use. Three polymorphic equality helpers remain explicit because
simplification may introduce calls after the grouping plan is made.
The native kernel must check every rebuilt theorem. Whole-graph costs
and export counts can still rise.

The comparison rejects another closed RH input, a different final
application, an unexpected axiom set or a second data supplier.
Rewriting a proof can remove the name of a folded lemma. The explicit
root-production checks therefore run before embedding.

## Native targets and measurements

| Lean target | Scope |
| --- | --- |
| `+RHRedDiscNext.Spine.Data:leanArts` | New arithmetic, without packing |
| `+RHRedDiscNext.Radial:leanArts` | E against A |
| `+RHRedDiscNext:leanArts` | E and F |
| `+RHRedDiscNext.Whole:leanArts` | E and G independently of F |
| `+RHRedDiscNext.All:leanArts` | Optional common module for A through G |

The default named module target omits G and the old comparison batch.
The optional All target depends on those earlier sources compiling.
Its structural deltas are signed counts of reachable compound nodes.
They cannot establish ERC savings.

The independent native `measure-erc.sh` uses that common All module for
seven separate exports and reuses the sibling package's `count-erc.pl`.
The operator supplies the checked build's LEAN_PATH, with this package
first, and the corresponding RHRED_COMMIT. It requires the existing
native LeanExport 3.1.0 installation. It writes one stream per theorem
and two TSV tables in a fresh native directory. E−C isolates the change
to the data proof. F−E tests the arithmetic pass. G−F tests the added
freedom to compact the analytic and shared dependencies. Negative
differences mean fewer records. The script runs separately from Lake.

The data proof adapts the compact GRH sources of Levent Alpöge with
Claude, copyright 2026 Anthropic, PBC. See LICENSE and NOTICE.
The comparison and packing code build on RHRed.RadialCheck,
RHRedPrimeRootDisc.Compare and PrimeRootPacking at the reference revision.
