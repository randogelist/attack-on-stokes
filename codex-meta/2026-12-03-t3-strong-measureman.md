# What would close the periodic Strong Measureman theorem?

Edited record of the 3 December 2026 discussion, through [the published integration at `91bb552`](https://github.com/randogelist/attack-on-stokes/commit/91bb5525853e7933567925ffecaca1963c3bb238).

## What did we mean by A-Tier?

The project owner asked for an unconditional Lean proof of `T3_STRONG_MEASUREMAN` (SM-T09). Fix any viscosity ν > 0. Draw a smooth, mean-zero, divergence-free field on the unit three-torus from the specified Gaussian law, whose real Fourier coordinates have variances exp(−2|k|²). The theorem must prove that, with probability one, an exact global regular unforced GGH representative has **that draw as its initial field**. The choice of law stays fixed as the error tolerance changes. The register gives the statement and its proof obligations. [Endpoint definition](https://github.com/randogelist/attack-on-stokes/blob/91bb5525853e7933567925ffecaca1963c3bb238/B-Tier-Major-Major/Strong_measureman.txt)

## Which global witness did we choose, and why?

Section 9 allowed compatible finite-window charts with a glued ordinary trajectory. We chose `PhysicalFamily.Global` and `PhysicalFamily.trace` because both directions could be checked on the actual orbit. Every ordinary global solution supplies strict M7 charts with its original trace. Conversely, a compatible family yields a global solution whose velocity and mean-zero pressure agree with the representatives on every closed window. That construction proves membership in the family whose traces the endpoint measures. [Physical family and realization](https://github.com/randogelist/attack-on-stokes/blob/91bb5525853e7933567925ffecaca1963c3bb238/B-Tier-Major-Major/StrongMeasuremanPhysicalFamily.lean)

## What do 88 checked boxes tell us?

At this snapshot 88 of the 100 ZERGRUSH checkpoints had recorded evidence. They include definitions, written estimates, and Lean proofs. The register marked six supplementary entries as verified together (SM-T01 and SM-T03 through SM-T07). The `!=!` message to the runners identified those entries and their verification commit. SM-T09 stayed open. [Checklist at the snapshot](https://github.com/randogelist/attack-on-stokes/blob/91bb5525853e7933567925ffecaca1963c3bb238/ZERGRUSH/README.md) · [Verification commit](https://github.com/randogelist/attack-on-stokes/commit/6f0c6446ded9a8ba72bb9e4fa484101e640c6452)

## What result would finish the proof?

Let K be the supremum of the native spherical Galerkin actions, each measured up to the **original draw’s** QFB time. Lean proves that the probability of failing global admission equals the limiting probability of K exceeding a growing threshold. SM-T08 must show that for every ε > 0 there is a finite M with probability less than ε that K > M, at each fixed positive viscosity. This single estimate would give SM-T09. At ν = 8 the written estimate gives Pr(K > 92) ≤ 3 exp(−100). The remaining proof has to work even when ε is smaller than that bound. [Lean equivalence](https://github.com/randogelist/attack-on-stokes/blob/91bb5525853e7933567925ffecaca1963c3bb238/B-Tier-Major-Major/StrongMeasuremanRegisteredTorus.lean) · [Written estimate, §7](https://github.com/randogelist/attack-on-stokes/blob/91bb5525853e7933567925ffecaca1963c3bb238/B-Tier-Major-Major/T3_CylinderActions.txt)

The final merge supplied a way to use one finite computation. Under bounds on the initial field, a passing action at sufficiently fine resolution proves that the original solution lasts past the observation time. If that time reaches the draw’s QFB time, global regularity follows. The remaining probability question is how often such a test passes under the fixed Gaussian. [Resolved observation theorem](https://github.com/randogelist/attack-on-stokes/blob/91bb5525853e7933567925ffecaca1963c3bb238/B-Tier-Major-Major/StrongMeasuremanResolvedObservation.lean)

## How did the workers coordinate?

The workers split the proof into measurability of the sampled actions, realization of the original trace, and the fixed-law budget estimate. The main worker used the register and the 100-step checklist to bring those results together. Topic branches and their worktrees stayed local. After verification, the main worker merged into local `main`, checked ancestry before deleting merged branches, and published only the existing GitHub `main`. [Closure plan](../endpoints/T3_STRONG_MEASUREMAN_PLAN.md) · [Repository workflow](../AGENTS.md)
