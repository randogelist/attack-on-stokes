# M149 and Dirichlet GRH on Leaner 3

**[The checked equivalence](Conclusion.lean)** relates the literal machine on its blank tape to the open-strip statement for all Dirichlet characters. There are no additional mathematical premises. A separate theorem applies the compact GRH proof to show that M149 never reaches its terminal label.

| Theorem | Statement |
| --- | --- |
| `M149.blank_iff_grh` | `(¬ M149.Halts M149.blank) ↔ DirichletLZerosOnLine` |
| `M149.blank_never_halts` | `∀ k : ℕ, (M149.run k M149.blank).q ≠ 149` |

The machine starts in state 0 on a two-way tape filled with zeros. It has 149 working states and terminal label 149. All 298 actions in [Core.lean](M149/Core.lean) matched the [shared CSV](../Dirichlet_GRH_149.csv). Run `python3 verify_table.py` from this directory for the static transcription check.

## Theorems and trust

The [compiler output](evidence/Conclusion.txt) lists the axioms for each endpoint. [CheckProof.lean](CheckProof.lean) traverses the constants used in the types and proof terms. Its [report](evidence/CheckProof.txt) lists the matches from a fixed set of declarations. Neither `New.grh` nor `LFunction_eq_zero_re` occurs in the dependencies of the equivalence. Both occur in the separate proof of nonhalting.

`DirichletLZerosOnLine` quantifies over all characters of all positive moduli, including modulus one. For each zero in the open critical strip, it asserts that the real part equals one half.

| Declaration | What Lean checked | Axioms reported |
| --- | --- | --- |
| [`M149.Anchored.grid_of_grh`](Supply.lean) | Dirichlet GRH implies `GridFormula` | Standard three |
| [`M149.dirichlet_of_nonhalting`](M149/Converse.lean) | Nonhalting implies Dirichlet GRH | Standard three |
| `M149.iff_of_finite` | Equivalence given `Bounded.checkAll = true` | Standard three |
| `M149.nonhalting_of_dirichlet` | Dirichlet GRH implies nonhalting | Standard three and native evaluation |
| `M149.blank_iff_grh` | Equivalence for the literal blank tape | Standard three and native evaluation |
| `LFunction_eq_zero_re` | The imported compact GRH theorem | Standard three |
| `M149.blank_never_halts` | No natural step count reaches label 149 | Standard three and native evaluation |

The standard three are `propext`, `Classical.choice` and `Quot.sound`. The additional compiler-trust axiom is `M149.Bounded.cert._native.native_decide.ax_1_1`. It enters through [NativeCert.lean](M149/NativeCert.lean), which computes the Boolean certificate for the 20,041 bounded comparisons in [Finite.lean](M149/Finite.lean). Neither analytic hypothesis from the old [conditional theorem](M149/AnalyticReduction.lean) is a premise of the new equivalence.

## How the gap closed

1. [M149Samples](M149Samples.lean) obtains weighted real samples for every primitive inducer from the universal resolvent. [Spectrum](Spectrum.lean) sums the zero contributions with analytic multiplicities and proves the moment identity and the uniform bound. [Wave](Wave.lean) adapts the single-wave calculation from M40.
2. [PrimeRows](PrimeRows.lean) computes the same moments for the once-integrated von Mangoldt sum. [GammaStep](GammaStep.lean) proves the step-two gamma recurrence and character parity counts. [Arch](Arch.lean) connects the samples with the actual factor and L-function slopes and proves the anchor bounds at 2.
3. [Kernel](Kernel.lean), [KernelBound](KernelBound.lean) and [KernelMoment](KernelMoment.lean) integrate the gamma correction. The proof uses even real samples and an elementary integral in place of a separate contour estimate.
4. [Supply](Supply.lean) matches the two compact profiles at all ordinary moments after a square-root substitution. [EvenBase](EvenBase.lean) uses [moment uniqueness](RHRedWeakPNT/M40/Moments.lean) to recover the profiles and infer `GridFormula`. The finite computation and the established machine proof then yield the result.

## Build record and dependencies

Leaner 3 checked the standalone sources incrementally on 23 December 2026 with Lean 4.33.0. The [module record](evidence/modules.json) covers the 32 proof source files. The dependency check is a separate 33rd file. All 33 match the worker copies byte for byte. The 17 original modules and the CSV match [ed47fc67b](https://github.com/randogelist/attack-on-stokes/tree/ed47fc67be85f4544b4b7522be1a3c56b83595b8/rh-red/m149/leaner-03). The drafting comment in `M149Samples.lean` predates the successful [sample build](evidence/M149Samples.txt) and is retained for byte identity.

This directory is the module root. The final target is `Conclusion`. The [toolchain file](lean-toolchain) pins Lean. The build used cached project dependencies, including Mathlib, [ProductTransfer](../../../LeanCutout/CompilePackets/RemoteAHVR/upstream/ProductTransfer.lean), [KTheta6N.Spine.PNTA_Consequences](../../../KTHETA_6N_ZETA5/KTheta6N/Spine/PNTA_Consequences.lean) and the compact GRH package's `Main` and `Statements`. The compatible [Wiener module](../../../KTHETA_6N_ZETA5/KTheta6N/Spine/PNTA_Wiener.lean) places its difference operator in the `KTheta6N.Wiener` namespace.

The [axiom reports](AXIOMS.txt) include the original conditional theorems and the new proofs. This direct worker build has no scheduler receipt. Its evidence is scoped to the incremental build with those imports. There was no full rebuild, independent kernel replay or final certification. Compiled outputs stayed on Leaner.

## Source history

[Core.lean](M149/Core.lean) represents the two halves of the tape as streams of bits. The transition proofs in [Rules](M149/Rules.lean), [Local](M149/Local.lean) and [Blocks](M149/Blocks.lean) describe how the machine edits finite words. [Copy](M149/Copy.lean), [Division](M149/Division.lean) and [Loops](M149/Loops.lean) prove the iterations used in [Product](M149/Product.lean). [Search](M149/Search.lean) connects the five passes to the exhaustive search from the blank tape.

[Converse.lean](M149/Converse.lean) and [Bounds.lean](M149/Bounds.lean) adapt the [M149 arithmetic proofs](https://github.com/randogelist/attack-on-stokes/tree/70d93ae3eadebcfaa35076f32ce60d81d31e1015/rh-red/RHRed/GIGAGP/M149Proof) and [PrimeLimit](https://github.com/randogelist/attack-on-stokes/blob/70d93ae3eadebcfaa35076f32ce60d81d31e1015/rh-red/weakpnt/RHRedWeakPNT/M149/PrimeLimit.lean). [ZeroFormula.lean](M149/ZeroFormula.lean) adapts the [analytic proofs](https://github.com/randogelist/attack-on-stokes/tree/6ac9abf4c3a9a1275bb5db84644b0e14395722b7/rh-red/weakpnt/RHRedWeakPNT/M149).

The proof uses the [compact GRH source](https://github.com/randogelist/attack-on-stokes/blob/728be16a5e92bf27ede34524627a70843c681979/LeanCutout/Library/AHVR-4330-v6/file_0000000074588243b694003a9dc7fac8-v1/dependencies/compact-4330/project/src/Main.lean), the [universal resolvent](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT/main.lean), and [M40 moments](https://github.com/randogelist/attack-on-stokes/tree/35cc1d4f4ae841b322d6daa99b43bb48c48d075b/rh-red/weakpnt/RHRedWeakPNT/M40). The cutoff integral and gamma recurrence adapt the project's [Riesz calculation](https://github.com/randogelist/attack-on-stokes/tree/77cd6cc79ed4438470b5f8bb1881453537980101/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine).
