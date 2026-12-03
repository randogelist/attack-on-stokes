# D1-TRANSFER · NSE_AB_DIMENSIONAL_EXTENSION

**B-Tier status.** Open beyond the deductions below.

**Target.** For each stated dimension and fixed positive viscosity, relate the universal whole-space and periodic propositions to the two corresponding Fourier tests. Accept physical transfer only after both domain-to-domain implications are independently supplied. An equivalence of the two transfer questions is a valid intermediate output.

**Hypotheses.** Use the actual native datum, regularity, maximal-front and obstruction contracts on each domain. The arbitrary-dimensional import takes WholeSpaceInputs for every whole-space datum and PeriodicInputs for every periodic datum. Its Euclidean datum is divergence-free Schwartz. A statement on the larger H∞ core needs its own domain argument.

$$
(A_\nu\iff B_\nu)\iff(O_{\mathbb R^3,\nu}\iff O_{\mathbb T^3,\nu}).
$$

### S1

**In three dimensions the A/B equivalence is exactly an equivalence of two obstruction propositions.**

At fixed ν>0, negating universal whole-space solvability gives a smooth datum with no global velocity/pressure. On the periodic side a finite maximal front must exceed every preterminal H¹-squared bound by the H¹ continuation theorem. A finite endpoint Fourier budget would continue that same front past its own endpoint. Conversely a global solution would extend past the finite maximal front, contradicting maximality. Thus ¬A↔O_R and ¬B↔O_T, hence (A↔B)↔(O_R↔O_T).

### S2

**In arbitrary fixed d the supplied whole-space and periodic analytic packages give two separate universal Fourier tests.**

For every divergence-free Schwartz datum on Rᵈ choose its WholeSpaceInputs (front, Friedrichs family and estimates), and for every periodic admissible datum choose its PeriodicInputs (front, Galerkin tower, estimates and approximation). The per-datum equivalences identify regularity with finite viscosity-normalized peak on every window of length n+1. Quantify over each native class to obtain A_d↔F_R and B_d↔F_T.

### S3

**The two possible directions are independently necessary.**

Composition gives (F_R↔F_T)↔(A_d↔B_d). On the 3D obstruction formulation O_R⇒O_T gives B⇒A by contrapositive, and O_T⇒O_R gives A⇒B. Neither logical composition supplies a physical construction of a missing obstruction. A same-domain theorem establishing both propositions for a particular d would also settle that particular equivalence.

Uses [S1](#s1), [S2](#s2).

**Scope of the conclusion.** Both cross-domain implications remain unconstructed in general, as do missing per-datum analytic packages. Shared notation for the two peak tests provides no direction. The all-dimensional Euclidean source uses solenoidal Schwartz data; extending its quantifier to the H∞ core is an additional theorem. The 3D literal C1 and arbitrary-d contracts require separate comparison.

[Registered assignment](https://github.com/randogelist/attack-on-stokes/blob/057d76e9dd64511f79dba0885e917434f01d892b/parallel-bridge-workflow/stage_1/D1-TRANSFER.txt) · [equivalence_iff_obstruction_transfer](https://github.com/randogelist/attack-on-stokes/blob/3ae4999d4d8ed28578532b64fe35872c38a90812/LeanCutout/Library/NSEABReduction/file_0000000039f88210bb5e4ca0cb74beba-v1/NSEABReduction.lean#L98) · [modified_nse_dimension](https://github.com/randogelist/attack-on-stokes/blob/3ae4999d4d8ed28578532b64fe35872c38a90812/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/AllDimensions.lean#L49) · [fourier_transfer_iff](https://github.com/randogelist/attack-on-stokes/blob/3ae4999d4d8ed28578532b64fe35872c38a90812/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/AllDimensions.lean#L61) · [Datum](https://github.com/randogelist/attack-on-stokes/blob/3ae4999d4d8ed28578532b64fe35872c38a90812/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/Euclidean.lean#L77)

<!-- begin: local Lean endpoint chain -->
## Local Lean endpoint chain

- [`MethbokeAddon.NSEABReduction.equivalence_iff_obstruction_transfer`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Library/NSEABReduction/file_0000000039f88210bb5e4ca0cb74beba-v1/NSEABReduction.lean#L98) · [selector H0108](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/CompilePackets/Historical/HP01/DumpEndpoints/H0108/Check.lean) (theorem). Literal 3D equivalence between the unforced physical A/B equivalence and equivalence of the two source obstruction propositions at ν>0.
- [`finite_front_exceeds_every_H1_bound`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Library/NSEABReduction/file_0000000039f88210bb5e4ca0cb74beba-v1/NSEABReduction.lean#L49) (theorem). On a finite periodic maximal front the H¹-squared value exceeds each natural bound at a preterminal time.
- [`finite_front_fails_endpoint_budget`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Library/NSEABReduction/file_0000000039f88210bb5e4ca0cb74beba-v1/NSEABReduction.lean#L61) (theorem). Finite periodic lifespan contradicts finiteness of the Fourier budget on its own endpoint window.
- [`Datum`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/Euclidean.lean#L77) (structure). All-dimensional whole-space datum is a divergence-free Schwartz map on Euclidean space.
- [`modified_nse_dimension`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/AllDimensions.lean#L49) (theorem). Given WholeSpaceInputs for each Euclidean datum and PeriodicInputs for each periodic datum, relates A and B separately to the universal Friedrichs and lattice Galerkin Fourier tests.
- [`fourier_transfer_iff`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/AllDimensions.lean#L61) (theorem). For the same supplied packages, equivalence of the universal Fourier tests is equivalent to A_d↔B_d.

1. [S1](#s1). *Cutout input:* `MethbokeAddon.NSEABReduction.equivalence_iff_obstruction_transfer`, `finite_front_exceeds_every_H1_bound`, `finite_front_fails_endpoint_budget`. Negating A produces an existential datum on R³; a non-global periodic maximal front violates both the preterminal H¹ and endpoint Fourier bounds. Negating the two universal regularity propositions and using these source equivalences gives precisely the stated obstruction reduction.

2. [S2](#s2). *Cutout input:* `Datum`, `modified_nse_dimension`. Fix d and ν>0 and supply the two universally quantified native input families. Apply the separate per-domain equivalences under the data quantifiers, preserving Schwartz data on Rᵈ and the admissible smooth data on the periodic side.

3. [S3](#s3). *Cutout input:* `MethbokeAddon.NSEABReduction.equivalence_iff_obstruction_transfer`, `fourier_transfer_iff`. Compose the two per-domain equivalences with the proposed Fourier-test implication in its given direction. For the 3D obstruction formulation take contrapositives: O_R⇒O_T gives B⇒A and O_T⇒O_R gives A⇒B. Neither missing implication follows from this equivalence of questions.

**Target identity.** (A₃↔B₃)↔(O_R↔O_T); under wp,pp at the same d,ν, (F_R↔F_T)↔(A_d↔B_d).

**Closure.** Both transfer directions remain open in general. The local reduction neither transports data/trajectories nor constructs a counterexample; extending the Euclidean universal test from Schwartz to H∞ would need its own argument.

### Lean formalization plan

[Lean source for `Spine.Bridges.D1_TRANSFER`](../../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/D1_TRANSFER.lean) · conclusion `AttackOnStokes.Bridges.D1_TRANSFER.conclusion`.

| Lean proposition | Mathematical obligation | Uses earlier steps |
| --- | --- | --- |
| `step1` | [S1](#s1) In three dimensions the A/B equivalence is exactly an equivalence of two obstruction propositions. | — |
| `step2` | [S2](#s2) In arbitrary fixed d the supplied whole-space and periodic analytic packages give two separate universal Fourier tests. | — |
| `step3` | [S3](#s3) The two possible directions are independently necessary. | [S1](#s1), [S2](#s2) |
<!-- end: local Lean endpoint chain -->

### Finite-horizon GGH closure

The [GGH closure module](../../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/D1GGHClosure.lean) connects the [constructive conjecture M7](../../B-Tier-Major/ConstructiveConjecture.txt) to the native `ModifiedNSE.AllDimensions` statements. Fix a finite dimension and positive viscosity. On each positive integer horizon use a specified `GGHRegularRetraction` onto data admitting a native unforced solution on that slab. On the whole space the datum is solenoidal Schwartz. On the unit torus it is smooth, solenoidal and mean zero. The project's M7 conjecture on the whole space ranges over the larger solenoidal H∞ class. This endpoint uses its restriction to the native Schwartz core.

| Declaration in `AttackOnStokes.Bridges.D1_TRANSFER` | Conclusion given a maximal front for every native datum |
|---|---|
| `nse_iff_m7_readouts` | On each domain, global regularity for all native data is equivalent to exact readout on every positive integer horizon. |
| `nse_equivalence_iff_m7_transfer` | In each finite dimension, A ↔ B is equivalent to transfer of this exact-readout property in both directions. |
| `nse_closure_of_m7` | Given M7 exact readout on both domains, A and B both hold. |

Leaner WSL compiled the module with Lean 4.33.0 and the Spine packet's pinned Mathlib foundation. A separate Lean process imported the resulting module and checked all three declarations. Each axiom report listed only `propext`, `Classical.choice` and `Quot.sound`.

A finite maximal lifetime is shorter than some integer horizon. A solution read out on that horizon contradicts maximality. Conversely, a global solution restricts to each slab and the GGH retraction fixes every admitted datum. The analytic input still needed in dimensions covered by M7 is a calibrated native family with exact readout for every required datum and horizon. Dimensions zero and one already have a separate proof in [LowDimTransfer.lean](../../parallel-bridge-workflow/stage_1/D1-TRANSFER/LowDimTransfer.lean).

### A sufficient action bound on each amplitude ray

Fix one datum $a$, one positive integer horizon and one domain. Vary the amplitude $x$ from zero to one. Scalar multiplication preserves the native data conditions on both domains. Write $S$ for the critical norm of $a$ and $D>0$ for the product constant on this slab. The CE08 exact-reference estimate admits a neighbour of an already admitted centre when the critical distance is strictly below its defect radius. [Native amplitude paths](../../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/D1AmplitudeData.lean)

Suppose zero is admitted and the physical action at every admitted centre on this ray is bounded by the same $B$. The minimum guaranteed radius is

$$
r_B=\frac{\nu}{4D}\exp\!\left(-\frac{108D^4}{\nu^3}B\right).
$$

Any positive integer $m$ with $m r_B>S$ suffices. For a target amplitude $0\leq\theta\leq1$, start at zero and use the points $j\theta/m$. Each step has critical distance at most $S/m<r_B$. Thus the CE08 estimate applies at every successive centre, including the last step to the target. Equivalently, if amplitude one is missing despite the local CE08 estimate and the zero seed, the action exceeds every finite bound at some admitted amplitude on this same slab. [Finite-step proof and obstruction](../../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/D1RayContinuation.lean)

In the planar specialization, let $L$ be the unscaled datum's energy norm. The slab energy inequality, integrated dissipation, and homogeneous interpolation give $V(x)\leq(xL)^4/(2\nu)$. The resulting common radius is $\nu\exp(-54D^4L^4/\nu^4)/(4D)$. The Lean statement takes these observations and their identification with the action as hypotheses. Applying the all-dimensional theorem requires the actual CE08 admission estimate and a finite bound on admitted-centre actions for each native datum and horizon. The bound can vary with both. [Planar estimate](../../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/D1DefectRadius.lean)
