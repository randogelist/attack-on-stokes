# Fixed-shift Hardy–Littlewood under Chan’s mean-square conjecture

The native target is `+HLChan.main:leanArts` in this package.
The theorem `MasterPackage.HardyLittlewood.HARDY_LITTLEWOOD_OF_CX_CHAN_MS`
takes exactly one conjectural argument, `CX_CHAN_MS`. It concludes the
project’s weighted fixed-shift law and the ordinary prime-tuple
asymptotic, including convergence and positivity of the singular product.

## Hypothesis

Use [Chan, equation (2) and Conjecture 2](https://arxiv.org/pdf/math/0503441)
at integer cutoffs and orders at least two. The box contains all distinct
positive shifts from 1 through B. Each shift d is stored as d − 1,
so the summand evaluates the stored pattern at n + 1. Translating all
shifts preserves the number of forbidden residues at each prime.
The sum over k-element subsets is multiplied by k! to count all
orderings, including tuples with local obstructions. The singular
series is the Euler product of [Montgomery and Soundararajan, (2)–(3)](https://arxiv.org/pdf/math/0409258).

## Proof

1. `Spine/MeanSquare` retains one nonnegative summand in a fixed box and
   identifies the exact boundary term when the starting point changes.
2. `Spine/Limit` takes ε = 1/2, squeezes the normalized squared error
   to zero and restores the missing first term.
3. `Spine/Convergence` identifies the distinct roots above the largest
   shift and bounds the tail by a constant times the inverse square.
4. `Spine/Singleton` uses the repository’s Wiener proof of the prime
   number theorem for the remaining one-shift case.
5. `main` applies the existing ordinary-count transfer to the weighted law.

The package uses the repository’s local Lean 4.33.0 dependencies.
The premise remains open. The printed axiom report concerns dependencies
of the proof and does not discharge the explicit premise. This target
does not include the separate quantitative, growing-shift or RH results.
