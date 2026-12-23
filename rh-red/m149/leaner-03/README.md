# M149 on Leaner 3

On 23 December 2026, Leaner 3 checked the 17 Lean source files here with Lean 4.33.0. The main unconditional result is **if M149 runs forever from the blank tape, then Dirichlet GRH holds**. The implication from GRH to nonhalting still has two analytic hypotheses.

## What Lean checked

All names below are in the `M149` namespace. The machine starts in state 0 on a two-way tape filled with zeros.

| Theorem | Result |
| --- | --- |
| [`blank_iff_comparisons` and `halt_iff`](M149/Search.lean) | The machine runs forever exactly when every admissible product comparison holds. A violated comparison is equivalent to halting. |
| [`dirichlet_of_nonhalting`](M149/Converse.lean) and [`on_line`](M149/Result.lean) | Nonhalting implies that every zero of every Dirichlet L-function in the open critical strip has real part 1/2, including modulus 1. |
| [`bounded_products`](M149.lean) | All 20,041 comparisons with $2 \le q < 100$ and $q < n < 256$ hold. |
| [`conditional_kernel` and `conditional_equivalence`](M149/AnalyticReduction.lean) | Under the analytic hypotheses below, nonhalting is equivalent to Dirichlet GRH. The first theorem also takes the finite check as a premise. |

The two remaining hypotheses in [ZeroFormula.lean](M149/ZeroFormula.lean) are

1. `HadamardIdentity` gives the weighted sum over open-strip zeros in terms of completed logarithmic derivatives at 2.
2. `DirichletLZerosOnLine → PerronEstimates` supplies the smoothed explicit formula under GRH with bounds on the residue and remainder.

The proof of `sufficient` combines these inputs with the character estimates to obtain the grid estimate used in [Bounds.lean](M149/Bounds.lean). Neither analytic hypothesis is proved here. The truth of GRH and the behavior of M149 on the blank tape remain open.

## Machine and finite check

[Core.lean](M149/Core.lean) represents the two halves of the tape as streams of bits. The transition proofs in [Rules](M149/Rules.lean), [Local](M149/Local.lean) and [Blocks](M149/Blocks.lean) describe how the machine edits finite words. [Copy](M149/Copy.lean), [Division](M149/Division.lean) and [Loops](M149/Loops.lean) prove the iterations used in [Product](M149/Product.lean). [Search](M149/Search.lean) connects the five passes to the exhaustive search from the blank tape.

From this directory, run `python3 verify_table.py` to compare the 298 actions in the Lean definition with the [shared CSV](../Dirichlet_GRH_149.csv). This is a static transcription check.

[Finite.lean](M149/Finite.lean) uses the bit lengths of $p^{64}$ and two prefix sums to bound the triangular products. It proves that `Bounded.checkAll = true` suffices for the bounded range. [NativeCert.lean](M149/NativeCert.lean) proves that Boolean equality by `native_decide`.

The [axiom reports](AXIOMS.txt) for the machine theorems, the implication from nonhalting to GRH and `conditional_kernel` list only `propext`, `Classical.choice` and `Quot.sound`. The finite computation adds `Bounded.cert._native.native_decide.ax_1_1` to the reports for `bounded_products` and `conditional_equivalence`.

## Source and verification scope

This directory is a standalone module root. The final module is `M149.AnalyticReduction`. The direct native build used existing compiled dependencies, including Mathlib, `ProductTransfer`, `KTheta6N.Spine.PNTA_Consequences` and `Statements`. The [toolchain file](lean-toolchain) pins Lean. The sources preserve the worker's line endings.

The evidence covers these files on Leaner 3. There is no scheduler receipt for this standalone build, no full repository rebuild and no final certification. Compiled outputs stayed on the worker. The [Leaner 2 results](../README.md#lean-scope) cover a separate implementation in `GPArithmetic.M149`.

[Converse.lean](M149/Converse.lean) and [Bounds.lean](M149/Bounds.lean) adapt the [M149 arithmetic proofs](https://github.com/randogelist/attack-on-stokes/tree/70d93ae3eadebcfaa35076f32ce60d81d31e1015/rh-red/RHRed/GIGAGP/M149Proof) and [PrimeLimit](https://github.com/randogelist/attack-on-stokes/blob/70d93ae3eadebcfaa35076f32ce60d81d31e1015/rh-red/weakpnt/RHRedWeakPNT/M149/PrimeLimit.lean). [ZeroFormula.lean](M149/ZeroFormula.lean) adapts the [analytic proofs](https://github.com/randogelist/attack-on-stokes/tree/6ac9abf4c3a9a1275bb5db84644b0e14395722b7/rh-red/weakpnt/RHRedWeakPNT/M149).
