# A stronger ordinary density bound for Collatz

**Leaner-02 verified the estimate with exponent 103.** For positive integers at most X, count those whose ordinary Collatz orbit reaches 1. The share converges to a number δ₁ satisfying

    1 / 10^(10^(10^103)) < δ₁ ≤ 1.

The exponent used in the corresponding decimal estimate was 225 at the previous verified checkpoint. Smaller exponents mean larger lower bounds. Even the new estimate is extremely small. The result leaves both density one and the universal Collatz conjecture open.

[Theorem at the checked commit](https://github.com/randogelist/attack-on-stokes/blob/f51f3f92103d6033395db57a9acffb916a2858bc/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/TowardOne/main.lean#L672) · [Arithmetic check](check.py)

## What changed

| Verified stage | Decimal exponent | Main improvement |
|---|---:|---|
| Prior proof | 225 | Earlier window argument |
| First optimization | 139 | Use the mass of one binomial slice and raise the coefficient order one step at a time |
| Second optimization | 124 | Separate the two tails, track parity and take the least integer cutoff for the sixth-power estimate |
| Central histogram | 103 | Use a uniform offset bound at each weight and restrict the costly estimate to central pairs |

The earlier exponent 218 was visible in the Windows.Shorter source. The comparison above lists the checkpoints with matching native passes in this work.

## How the gain is obtained

1. Below each new cutoff R, the preceding coefficient estimate pays for all but one factor of i+1. The extra factor is at most R. The first step uses the binomial mass per weight. The eighth moment now costs 2^1546.
2. On each side of the binomial distribution, the translates of well-separated weights fit inside that half. A coefficient divisible by two needs just two initial classes. An odd coefficient needs four, but the spacing at its leaves doubles. These two cases have the same upper bound.
3. For each fixed weight j, the offset sum of length-b words of that weight is at most 4^b. The proof subtracts it from the sum of 3^wt over words of weight at least j. This difference is nonnegative by a two-term induction.
4. For length n at least 2^336, split the word into a = floor(n/5) and b = n − a. Retain the two weights within w = n/2^161 of their respective means. At most 18 w² pairs need the Fourier estimate. A binomial tilt controls every other pair.

Writing err for the histogram discrepancy, the resulting estimate is

    n^6 err(n) ≤ A 2^n
    A = (16 + 18 · 6 · 11^8 · 2^1546) / 2^322.

The tail calculation only uses the histogram at lengths at least the chosen cutoff D. At D = 2^336 it fits the fourth-power budget. The median rank is 50D and 25D ≤ 10^103. The same fourth-power budget fails at 2^335 with these constants. This last arithmetic check concerns this specific bound and does not establish optimality of the method.

## Reproducibility

The exact source commit is f51f3f92103d6033395db57a9acffb916a2858bc. The assigned package was Local_bin/CollatzDeltaOne and the target was +CollatzDeltaOne.Positive.TowardOne.main:leanArts. The worker returned exit code 0 on attempt 1 of run 52855255602. The printed dependencies of TowardOne.central_density are propext, Classical.choice and Quot.sound. This is a scoped native build result. It carries no separate certification or database admission.

The source links below point to the exact project revision. Run `python check.py` in this folder to check the scalar inequalities and stage constants. The script does not invoke Lean.

- [Trimmed/Optimized/CrossEarly.lean](https://github.com/randogelist/attack-on-stokes/blob/f51f3f92103d6033395db57a9acffb916a2858bc/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Trimmed/Optimized/CrossEarly.lean)
- [Windows/Staged.lean](https://github.com/randogelist/attack-on-stokes/blob/f51f3f92103d6033395db57a9acffb916a2858bc/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Windows/Staged.lean)
- [TowardOne/main.lean](https://github.com/randogelist/attack-on-stokes/blob/f51f3f92103d6033395db57a9acffb916a2858bc/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/TowardOne/main.lean)
- [TowardOne/Tree.lean](https://github.com/randogelist/attack-on-stokes/blob/f51f3f92103d6033395db57a9acffb916a2858bc/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/TowardOne/Tree.lean)
- [TowardOne/Combine.lean](https://github.com/randogelist/attack-on-stokes/blob/f51f3f92103d6033395db57a9acffb916a2858bc/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/TowardOne/Combine.lean)
- [Windows/Spaced.lean](https://github.com/randogelist/attack-on-stokes/blob/f51f3f92103d6033395db57a9acffb916a2858bc/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Windows/Spaced.lean)
- [Windows/Refined.lean](https://github.com/randogelist/attack-on-stokes/blob/f51f3f92103d6033395db57a9acffb916a2858bc/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Windows/Refined.lean)
- [Windows/CentralEnergy.lean](https://github.com/randogelist/attack-on-stokes/blob/f51f3f92103d6033395db57a9acffb916a2858bc/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Windows/CentralEnergy.lean)
- [Windows/CentralCount.lean](https://github.com/randogelist/attack-on-stokes/blob/f51f3f92103d6033395db57a9acffb916a2858bc/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Windows/CentralCount.lean)
- [Windows/CentralTail.lean](https://github.com/randogelist/attack-on-stokes/blob/f51f3f92103d6033395db57a9acffb916a2858bc/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Windows/CentralTail.lean)
- [Windows/Rate.lean](https://github.com/randogelist/attack-on-stokes/blob/f51f3f92103d6033395db57a9acffb916a2858bc/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Windows/Rate.lean)
- [Windows/Central.lean](https://github.com/randogelist/attack-on-stokes/blob/f51f3f92103d6033395db57a9acffb916a2858bc/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Windows/Central.lean)
