# D1-TRANSFER working notes

[Retired static preparation packet](packet_done.md)

## Dimension two

[Mathematical argument and contract check](dimension-two.md). The Euclidean FiniteSlice constructor requires L^2 of each vector component. For each natural m, select an integer k >= m/2. Since |xi|^m <= (1+|xi|^2)^k, Plancherel bounds the angular Fourier moment on every compact window by the H^k bound. The factor (2 pi)^(-d) in spectralMoment cancels the Jacobian of the angular change of variables. On the torus the same global pair supplies ClassicalOn for every T > 0. Its initial value, zero velocity mean, zero pressure mean and equation are the fields recorded in Periodic.lean. The remaining verification work is a Lean proof of the local H^1 continuation theorem with smooth persistence and its assembly into the native contracts.

## Dimensions three and higher

- [Periodic to whole space](expanding-periodic-boxes.md). A uniform comparison Serrin bound gives compactness and identifies the limit on smooth prefixes.
- [Whole space to periodic, local pressure](local-pressure.md). The per-cube estimate controls both the local pressure and the distant pressure tail.
- [Whole space to periodic, limit identification](periodic-limit.md). A mixed norm with the cube supremum inside the time integral gives conditional uniqueness.
- [Per-cube alternative](per-cube-uniqueness.md). A uniform short-time modulus also suffices under the per-cube norm.
- [Energy scaling](energy-scaling.md) shows why the ordinary energy bounds alone cannot control the required Serrin norm in d >= 3.
- [Canonical time-trace interface](../../../Spine/bridges/D1TimeTrace.md) records the scalar almost-everywhere-to-every-time upgrade and its remaining representative-level obligations.
- [Unit-torus scaling](unit-torus-scaling.md) identifies the critical norm of the concentrating periodic data and proves a uniform initial window.
- [Smooth-prefix comparison](smooth-prefix.md) identifies the limiting norm before the Euclidean endpoint and detects finite termination.
- [Localized periodic initial window](localized-initial-window.md) gives convergence and uniform bounds for the opposite comparison on a common short interval.
- [Serrin continuation](serrin-continuation.md) gives the higher-order restart estimate on both domains.

The comparison bounds and exact native continuation assembly for the general-dimensional route remain open. The notes give mathematical arguments subject to the stated hypotheses.

## What the domain transfers still require

In three dimensions the forward dimensional implication can use a periodic-to-whole-space obstruction transfer immediately. A dimensional whole-space solution already meets the literal H0108 whole-space contract, and the periodic contracts agree in both directions. For the reverse implication, a whole-space-to-periodic obstruction transfer first yields the literal whole-space proposition from dimensional periodic regularity. Producing the dimensional whole-space conclusion then requires a suitable witness with all compact-window Fourier moments. A direct proof under the dimensional contracts can supply those moments as part of its solution. The separate H0108 contract-matching objective still requires the Euclidean upgrade on its own hypotheses.

For the expanding-period approximation, fix a dimension, viscosity, whole-space datum and finite horizon. The outstanding estimate is a bound independent of the periods along some sequence tending to infinity on that horizon. Qualitative regularity for each individual periodic datum allows its bound to depend on the period. Conversely, cutting a periodic datum off on larger balls gives whole-space data whose energies may grow with the number of cells. That direction needs local control uniform in the cutoff and a way to identify the periodic limit. Existing estimates on windows strictly before a possible singularity cannot on their own cross it.

Robinson's expanding-domain result controls selected data on an already smooth 3D time interval. Tao's Theorem 1.20(iii) assumes a periodic theory that allows forcing. Section 12 localizes the equation with a new forcing term. Applying either argument to the project's two unforced universal propositions requires an additional estimate or construction. These results also do not supply a theorem covering higher dimensions. [Robinson](https://arxiv.org/abs/2008.04725) and [Tao](https://msp.org/apde/2013/6-1/apde-v6-n1-p02-s.pdf).

The verified planar periodic uniqueness theorem removes the overlap-uniqueness hypothesis from the planar restart construction. A time of local existence controlled by the available initial bound is still needed. This is a separate dimension-two obligation.

## Evidence

- [Historical finite-front Lean receipt](finite-front-lean-receipt_done.txt) records the earlier exact-target check of [FiniteFrontTransfer.lean](FiniteFrontTransfer.lean) against its pinned dimensional build. It is not current-branch evidence.
- [Historical H0108 revision comparison](h0108-revision-comparison_done.txt) records the earlier source-scope comparison against a queued replay. It is not current certification.
- [Historical combined D1 receipt](combined-lean-receipt_done.txt) records the former 21-module run, warnings, axiom reports, and final completion signal. It is not current-branch evidence.
- [H0108 3D obstruction reduction native certification](https://github.com/randogelist/attack-on-stokes/actions/runs/46923960498)
- [H0108 replay passed on Leaner-03](https://github.com/randogelist/test/actions/runs/46927561984)
- Earlier local declaration readbacks are recorded under /var/tmp/mejor-native-4a8238d in D1-T3-reduction.log and D1-dimensional-support-verified.log.

The local mathematical route for the remaining Fourier-moment hypothesis is in [the 3D contract notes](dimension-three-contracts.md).

## Dimensions zero and one

At each viscosity, both native universal regularity propositions hold for `d ≤ 1`. A one-dimensional divergence-free Schwartz velocity has zero derivative, is constant, and vanishes at infinity. Its zero evolution has finite Fourier moments on every compact time interval. On the torus the smooth mean-zero solenoidal datum also vanishes. The two independent constructions give `AttackOnStokes.Bridges.D1_TRANSFER.transfer_le_one` in [LowDimTransfer.lean](LowDimTransfer.lean). Higher dimensions remain subject to the transport and continuation requirements above.
