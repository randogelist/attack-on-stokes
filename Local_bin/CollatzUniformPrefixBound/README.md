# CollatzUniformPrefixBound · PreLean r9

The primary target is `+CollatzUniformPrefixBound.main:leanArts` in `Local_bin/CollatzUniformPrefixBound`. The operator assigned this revision to Leaner 2 for a native work check. The earlier preparation archive mentioned Leaner 3. A work check and final certification require separate evidence.

## Statement

Let H halve even inputs and send odd inputs n to (3n+1)/2. Put m(n) = min over k ≥ 0 of Hᵏ(n) and γ = 5001/100000. The theorem `CollatzUniformPrefixBound.main` has the unchanged type `ConditionalClosure.Reciprocal20.COLLATZ_UNIFORM_PREFIX_BOUND`. It asserts the existence of one real C ≥ 0 such that

    #{1 ≤ n ≤ X | m(n) > Y} ≤ C X Y^(−γ)

for every integer X ≥ 0 and Y ≥ 1. In particular, Y is fixed across all starting values in each count. Time zero is included. The statement has no hypothesis about convergence to 1. The proof does not give a numerical C.

## Arithmetic reduction

The fixed real inequalities are separated from the algebra of powers. The new primary proof does not raise Lean's exponentiation threshold for the parity estimate. The order 5002, time parameter 524288, tilt 21/43 and exponent 5001/100000 are unchanged.

The parity proof uses A = 985/576, B = 122/113, r = 1561/1152, c = 6092/1807, q = 764/757 and u = 335/317. The six small comparisons in `CollatzPrefixCount/Spine/Numeric.lean` imply

    3^21 ≤ (A^6 B)^7 ≤ A^43,
    r^16 ≤ c^4 ≤ 2^7 q,
    q^33 ≤ u^5 q^3 ≤ r,
    r^528 ≤ (2^7 q)^33 ≤ 2^231 r.

Cancel the positive r in the last line. Root extraction then gives r8's original comparison. The exact exponent slack is 36784329/37127782400000. The largest integer in the six cross-products has 81 bits. The direct r8 comparison at exponent 527 required 5,591 bits.

The new `TiltBounds` module uses w = 3/2, k = 101/100 and d = 199/200 in the notation of `Arithmetic.tsv`. The 128-step comparison uses 18 blocks of length 7 and a final pair. The modulus estimate uses 76 = 4 · 19 and 124 = 4 · 31. Both binomial tilts use six blocks of length 6. The largest directly evaluated power in those 14 comparisons is 8.

The short-prefix calculation consumes exactly 3/100000 of the shell exponent. The reciprocal ratio is 2^(−1/5000) and the twentieth-root remainder has exponent −1/100000. All original public endpoint types are retained.

The independent BigInt calculation in `CheckArithmetic.mjs` reproduces the table of 20 strict inequalities and five identities. No Lean declaration imports the calculation or the table. The bit lengths measure integer sizes only. No native timing comparison has been made.

## Independent compilation targets

Each entry can be requested directly. Local module counts include the named module and its transitive project imports. They exclude the Lean and Mathlib libraries. The entries overlap.

| Native module target | Modules | What the source supplies |
| --- | ---: | --- |
| `+CollatzPrefixCount.Spine.Numeric:leanArts` | 1 | Six parity comparisons and exact exponent gaps |
| `+CollatzUniformPrefixBound.Spine.TiltBounds:leanArts` | 1 | Fourteen tilt comparisons |
| `+CollatzUniformPrefixBound.Spine.BXM:leanArts` | 43 | Joint estimate at every natural order m using primitive decay of order m+3 |
| `+CollatzUniformPrefixBound.Spine.Histogram:leanArts` | 45 | Dyadic histogram at any order and the specialization at 5002 |
| `+CollatzPrefixCount.main:leanArts` | 28 | Count estimate assuming the order-5002 histogram |
| `+CollatzUniformPrefixBound.main:leanArts` | 59 | Combines both branches without a histogram hypothesis |
| `+CollatzUniformPrefixBound.Bounds:leanArts` | 60 | Arbitrary-order mixing and weighted estimates with a shared C |
| `+CollatzUniformPrefixBound.Moving:leanArts` | 60 | Natural density zero for the moving exceptional set |
| `+CollatzUniformPrefixBound.Spine.Minimum:leanArts` | 10 | Attained minimum and the finite dyadic decomposition |
| `+CollatzUniformPrefixBound.Moments:leanArts` | 61 | Power moments, including the twentieth root |

The order-5002 histogram and the count implication can be checked separately. The primary target imports one extra local module for the reduced tilt inequalities. The optional estimates do not feed back into the proof of the prefix theorem. The primary module retains the original minimum-tail statement, the uniform count formulation, reciprocal summability at exponent 20 and the witness for `TaoTailInput`.

## Moving thresholds

For f from the natural numbers to the natural numbers, suppose that the starts with f(n) < Y have ordinary natural density zero for every fixed Y. This holds in particular if f tends to infinity, without any monotonicity assumption. Then the starts with m(n) > f(n) have ordinary natural density zero. The finite estimate is

    #{n ≤ X | m(n) > f(n)} ≤ C X Y^(−γ) + #{n ≤ X | f(n) < Y},

where all starts are positive. Choose Y large and then let X increase. This does not allow the choice f(n) = 1 for every n.

## Moment estimates

For 0 ≤ s < γ, let Tₛ(Y,X) sum m(n)^s over 1 ≤ n ≤ X with m(n) > Y. This minimum is the least value attained by the forward orbit. The finite dyadic step gives

    Tₛ(Y,X) ≤ Tₛ(2Y,X) + C 2^s X Y^(s−γ).

Since m(n) ≤ n, the tail vanishes at Y ≥ X. Induction on the gap between X and Y gives

    Kₛ = C 2^s / (1 − 2^(s−γ)),
    Tₛ(Y,X) ≤ Kₛ X Y^(s−γ),
    ∑_{n=1}^X m(n)^s ≤ (1 + Kₛ) X.

At s = 1/20 the tail exponent is −1/100000. No assertion is made at the critical exponent s = γ.

## Source and verification

The pinned configuration uses Lean 4.33.0 and the existing E-worker package `NativeMathlib433` at `../../LeanCutout/NativeMathlib/Mathlib433`. The r9 archive contains 63 Lean source files across all targets. The earlier `Spine/FixedDensity.lean` file remains in the checkout outside the r9 targets. `IMPORTS.tsv` gives direct imports in dependency order and identifies the targets that need each module.

The archive builds on PreLean r8 and retains both frozen statement files. The [r6 research revision](https://github.com/randogelist/attack-on-stokes/tree/3e4834503bc4ad76771e44763e4dc77164f3caf9/Local_bin/CollatzUniformPrefixBound) keeps the separate fixed-density extension. The [r6 native job](https://github.com/randogelist/test/actions/runs/52810189743/job/163469781812) built the repaired attenuation module and was cancelled before the complete target finished. That run supplies no result for r9.
