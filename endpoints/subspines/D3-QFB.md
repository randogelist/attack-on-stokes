# D3-QFB · QFB_DIMENSIONAL_EXTENSION

**B-Tier status.** Open beyond the deductions below.

**Target.** Give a dimension- and domain-specific matched-tail theorem with a documented cutoff, explicit weak-solution scope, restart trace, energy identity and future uniqueness. A global certificate needs a regular prefix through a compatible restart on the same trajectory.

**Hypotheses.** Begin with the source’s unit T³, ν>0 and solenoidal mean-zero L² datum. For each distinct target domain/dimension, state its energy class, LH existence and the estimates entering that target’s tail. At τ_Q=0 choose a strictly positive restart when invoking the strict restart statement.

$$
\tau_Q=\frac{\|a\|_2^4}{8\pi^2\nu^5},\qquad \delta>\tau_Q\qquad(\mathbb T^3).
$$

### S1

**The exact unit-T³ root gives a quantified regular tail of every Leray–Hopf path from the same datum.**

For ν>0 and mean-zero solenoidal a∈L², put τ_Q=‖a‖₂⁴/(8π²ν⁵). The root first supplies existence of a pair (u,G). For every such pair it gives HasSmoothTail at 2τ_Q and, separately, HasSmoothTail, TailEnergyEquality and UniqueFuture for every δ>τ_Q. The classical representative agrees with u(t) almost everywhere in space at each t≥δ.

### S2

**Each strict restart has its own energy equality and trace-level uniqueness.**

With E(t)=physicalEnergy(u(t)), the source equality reads E(t)+2ν∫_δ^t criticalGradientEnergy(G(r))dr=E(δ). The shift t↦u(δ+t), with shifted gradient, is itself Leray–Hopf for the L² trace represented by u(δ). Every other Leray–Hopf future for that trace agrees with the shift spatially a.e. at each nonnegative time. If τ_Q=0 choose δ>0 to use these strict-restart conclusions.

Uses [S1](#s1).

### S3

**A matched regular prefix and tail yield a single trajectory.**

Take a regular prefix beyond δ and identify its trace with u(δ). If the prefix and selected weak trajectory agree on an overlap past δ, their smooth representatives coincide pointwise there; the PDE then identifies normalized pressures. Glue across that overlap. Alternatively, obtain overlap by local classical uniqueness at the common smooth trace, or by extending the prefix past its endpoint to a global Leray–Hopf future at δ and applying UniqueFuture. A finite prefix alone does not instantiate that global future quantifier.

Uses [S2](#s2).

### S4

**Changing domain or dimension changes the tail theorem that is required.**

To repeat this argument one needs the new energy and weak-solution contract and a proved cutoff with the every-path, trace restart, energy equality and future uniqueness conclusions. The 3D cutoff is obtained in its native periodic normalization. A bound for survival of a chosen prefix or a special two-dimensional action estimate does not supply these quantifiers.

**Scope of the conclusion.** The periodic three-dimensional tail is a source theorem. Reaching it by a same-trajectory regular prefix is an independent condition; an all-data prefix or a corresponding all-dimensional matched-tail theorem is open here.

[Registered assignment](https://github.com/randogelist/attack-on-stokes/blob/057d76e9dd64511f79dba0885e917434f01d892b/parallel-bridge-workflow/stage_1/D3-QFB.txt) · [QUASI_FEFFERMAN_B_COMPOSED](https://github.com/randogelist/attack-on-stokes/blob/3ae4999d4d8ed28578532b64fe35872c38a90812/LeanCutout/Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/Endpoints/Root.lean#L15) · [QuasiFeffermanBStatement](https://github.com/randogelist/attack-on-stokes/blob/3ae4999d4d8ed28578532b64fe35872c38a90812/LeanCutout/Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/RootContract.lean#L52) · [cutoff](https://github.com/randogelist/attack-on-stokes/blob/3ae4999d4d8ed28578532b64fe35872c38a90812/LeanCutout/Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/Semantics.lean#L42) · [safeCutoff](https://github.com/randogelist/attack-on-stokes/blob/3ae4999d4d8ed28578532b64fe35872c38a90812/LeanCutout/Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/Semantics.lean#L45)

<!-- begin: local Lean endpoint chain -->
## Local Lean endpoint chain

- [`QuasiFeffermanB.QUASI_FEFFERMAN_B_COMPOSED`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/Endpoints/Root.lean#L15) · [selector PO07](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/CompilePackets/ProjectOwners/endpoints/PO07/Check.lean) (theorem). Assembles the actual unit-T³ every-path tail theorem by applying the tail chain to proved Leray–Hopf existence.
- [`Q01_LERAY_HOPF_EXISTENCE`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/Endpoints/LerayHopfExistence.lean#L35) (theorem). Provides the Leray–Hopf velocity/gradient pair from each periodic solenoidal mean-zero L² datum.
- [`EXACT_H1_ADMISSION_UNCONDITIONAL`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/CaloricNumericalAdmission.lean#L53) (theorem). Discharges the source’s ExactH1Admission numerical estimate for each positive viscosity.
- [`TAIL_CONCLUSIONS_FROM_EXACT_ADMISSION`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/RootAssembly.lean#L50) (theorem). Uses a matched positive-time reference after exact admission to prove all three strict-restart conclusions for every given periodic LH pair.
- [`Quasi_Fefferman_B_of_LH_existence`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/TailChain.lean#L44) (theorem). Combines existing LH existence and the unconditional exact numerical H¹ admission into the original three-dimensional tail statement.
- [`cutoff`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/Semantics.lean#L42) (def). Exact cutoff τ_Q=‖a‖⁴/(8π²ν⁵).
- [`safeCutoff`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/Semantics.lean#L45) (def). Closed safe time is 2τ_Q.
- [`TailEnergyEquality`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/RootContract.lean#L35) (def). Specifies the physical energy identity from δ using the original weak gradient trajectory.
- [`UniqueFuture`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/RootContract.lean#L42) (def). The time-shifted original trajectory is LH for the restart trace, and any global LH velocity from it agrees spatially a.e. at each nonnegative time.
- [`Q12_POST_CUTOFF_TRACE_UNIQUENESS`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/TailChain.lean#L29) (theorem). Derives UniqueFuture for every LH path and every δ strictly larger than its source cutoff.
- [`finite_cap_tail_overlap_of_same_path_ae`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/FiniteCapOverlap.lean#L58) (theorem). For a classical prefix and tail of the same underlying periodic path, upgrades source spatial-a.e. overlap to equal velocities and normalized pressures.
- [`finite_cap_splice_global_smooth`](https://github.com/randogelist/attack-on-stokes/blob/aa9f9ee9c5a1c2d43dd5b5c0d847f88865d62430/LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/WeakFouriermanB/FiniteCapGluing.lean#L133) (theorem). Builds the global physical smooth periodic splice from actual classical prefix/tail pairs agreeing on the required open overlap.

1. [S1](#s1). *Cutout input:* `QuasiFeffermanB.QUASI_FEFFERMAN_B_COMPOSED`, `Q01_LERAY_HOPF_EXISTENCE`, `EXACT_H1_ADMISSION_UNCONDITIONAL`, `TAIL_CONCLUSIONS_FROM_EXACT_ADMISSION`, `Quasi_Fefferman_B_of_LH_existence`, `cutoff`, `safeCutoff`. First take the proved LH existence witness; apply the universal tail part to any specified LH pair at the same datum and ν. The safe closed tail starts at 2τ_Q. The strengthened triple holds at every strictly later-than-τ_Q restart, with no change of trajectory.

2. [S2](#s2). *Cutout input:* `TailEnergyEquality`, `UniqueFuture`, `Q12_POST_CUTOFF_TRACE_UNIQUENESS`. Unfold the restart outputs: E(t)+2ν∫δᵗ‖G‖²=E(δ), and shifting this u gives one of the global LH futures for the represented trace u(δ). All other such futures have the same velocity; when τ_Q=0 choose δ>0 to use this strict-restart assertion.

3. [S3](#s3). *Cutout input:* `finite_cap_tail_overlap_of_same_path_ae`, `finite_cap_splice_global_smooth`, `UniqueFuture`. If the prefix already agrees with the selected path across an open overlap, the local overlap and splice results yield a single ordinary periodic global solution. Alternatively prove agreement by local classical uniqueness, or first extend the prefix compatibly to an actual global LH future from δ and then use UniqueFuture. A finite prefix alone cannot be put into that quantifier.

4. [S4](#s4). *B-Tier deduction.* The 3D deductions in S1–S3 require a new domain-specific every-path tail estimate, cutoff and trace-level uniqueness to extend to another dimension or to Rᵈ. A survival estimate for one ordinary trajectory does not supply these outputs.

**Target identity.** τ_Q=‖a‖₂⁴/(8π²ν⁵); every unit-T³ LH path has a smooth tail from 2τ_Q and a smooth tail, energy equality and unique future at each δ>τ_Q.

**Closure.** Exact source theorem on unit T³. Native overlap/gluing applies to a supplied compatible prefix on that same trajectory. Producing such a prefix for all data and proving a new matched-tail law in other dimensions/domains remain separate open obligations.

### Lean formalization plan

[Lean source for `Spine.Bridges.D3_QFB`](../../LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/D3_QFB.lean) · conclusion `AttackOnStokes.Bridges.D3_QFB.conclusion`.

| Lean proposition | Mathematical obligation | Uses earlier steps |
| --- | --- | --- |
| `step1` | [S1](#s1) The exact unit-T³ root gives a quantified regular tail of every Leray–Hopf path from the same datum. | — |
| `step2` | [S2](#s2) Each strict restart has its own energy equality and trace-level uniqueness. | [S1](#s1) |
| `step3` | [S3](#s3) A matched regular prefix and tail yield a single trajectory. | [S2](#s2) |
| `step4` | [S4](#s4) Changing domain or dimension changes the tail theorem that is required. | — |
<!-- end: local Lean endpoint chain -->
