# Grand RH conditional formal equivalence: native E06 V7 work-check

Status: successful native work-check for the exact revision below.
Not final certification, database admission, published binary, or an
unconditional proof of Grand RH. Later Euler coefficient extensions
are not covered by this receipt.

Source repository: randogelist/attack-on-stokes
Branch: langlands-angle
Source commit: 9c1f36a5e72b725e726793cfd659fea993152561
Package: langlands-assembly
Target: +LanglandsAssembly.GrandRHArithmeticSkeletonAudit:leanArts
Worker: leaner-e-06 (Leaner-06)
Lean: 4.33.0
Mathlib pin: db584cd6d46c92f209a44c0f1c829460d327499d
Request: grand-rh-completed-equivalence-9c1f36a5-e06-20261205-v7
Scheduler commit: 1950751e3fb5a785b58b6cabb72f72aa1b330d87
Run: 47537357113, attempt 1
Native job: 145727704342
Finished: 2026-12-05T15:40:46.387002+00:00
Native exit code: 0
Build completed successfully (8730 jobs).
Log: https://github.com/randogelist/test/actions/runs/47537357113/job/145727704342

The cache-only probes reported out-of-date targets, as expected.
The subsequent actual native build succeeded. The matched log
contains successful builds of GrandRHTaylorEquivalence,
GrandRHCompletedEquivalence and the integrated audit.

All 107 expected #print axioms entries were observed.
101 declarations use only standard Lean axioms (propext,
Classical.choice, Quot.sound). The same six historical project
axiom-dependent declarations listed in the V6 receipt remain.
All nine newly audited declarations are standard-axiom-only.
No sorryAx or declaration-uses-sorry diagnostic was observed in
the matching job. This is not an independent environment purity
audit or final certification.

The native theorem GRAND_RH_COMPLETED_ON_IFF_AAUR is a conditional
equivalence, with explicit PrimeCayleyContinuationInputs,
ContinuationDiskExactness, CompletedRightExactness,
ExactCompletedCoverage, and ExhaustiveCompletedCoverage hypotheses.
The completed data and actual automorphic universe also remain
explicit inputs. The arithmetic bound has not been proved.

## New candidate: scalar Laguerre generating formula

For x>=0 and |w|<1/5, put
 B(k,j)=(-1)^j choose(k+1,j+1) x^j w^k/j!.
The binomial vanishes when j>k. Its norm is bounded by the
summable separable majorant
 (5/4) (5|w|)^k (x/4)^j/j!.
Absolute summation permits exchange of rows and columns. The
finite row equals L_k^(1)(x) w^k. Shifting k by j and using the
binomial geometric series gives the column sum
 ((-x w/(1-w))^j/j!)/(1-w)^2.
Summing the columns by the actual complex exponential series
gives exp(-x w/(1-w))/(1-w)^2.

GrandRHLaguerreGenerating prepares this proof and uses the prior
EulerTaylorExchange module to construct PrimeCayleyContinuationInputs
from the actual Euler logarithmic-derivative germ, absolute moment,
pole-factor analyticity and genuine continuation. Neither a scalar
generating formula nor a Taylor coefficient identity is postulated
in the new receiving endpoint. The actual automorphic Euler germ,
absolute moment, continuation and coverage, and the universal
arithmetic cancellation estimate, remain external.

This new source candidate requires native verification. No new
custom axiom, placeholder, dependency change or proof of unconditional
Grand RH is claimed. Preserve the verified V7 revision unchanged.
