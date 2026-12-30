# A first-hit construction for Cuts

The file main.lean gives a conditional work target for the fixed site chosen by Difference. The two premises are NC111 and WindowEstimate Difference.site. Neither is asserted as an axiom. The intended unconditional endpoint is still Cuts (stopped Difference.site).

## What the modules establish

- Coarsen removes words below a common terminal count t with total payment at most 6^t (3/4)^N. Each other eligible word has exactly one lift among the 3^(t−r) lifts of a class. Taking limits gives exact averaging at every lower rank.
- Window, Outer and SurvivalRisk choose all lengths in the central interval of radius ceil(120 sqrt(r log r)) pairs about h = floor(.805r). Each length carries the actual first-hit weights. The offset is at most (25/4) 2^ℓ, which controls each residue density by 8. The continuation credit bounds the total mean by 1.001 times the stopped mass at h.
- Split, Primitive and Coarse expand the word offsets and project the resulting density. A retained character of order 3^j leaves order 3^(j−b) after the count b. The count cutoff gives j−b ≥ .031r, with strict slack in the logarithmic comparison.
- CountTail, OffsetTail and Discard bound the removed prefix mass. In particular P(Z_n > x) ≤ 4/(x+2) follows by splitting the first inverse bit. At threshold x=2^(2j)/3^b, put u=(7/4)^b/2^j. Since xu²≥1, the tail is at most 2u. Summing over the early bits gives 2(121/128)^j. This avoids a separate weight exception for the increment.
- RowsAt and AssembleCut align the pair tests and give the proposed witnesses at a common horizon. Both levels reduce the offsets of the same words. The two estimates below suffice for the original CutAt error of 4 exp(−5 log r).
- NC113 takes the limit using a diameter tending to zero. It gives the intercept-zero conclusion for x ≥ log Q, with any nonnegative upper envelope E from x−.22 onward. It makes no claim for the other intercept or the wider onset in the paper.

## Remaining mathematical work

1. NC111 in RowsAt. Prove the eventual primitive Fourier bound for the translated pair tests. The allowance of arbitrary positive ε accounts for finite horizons. The order and scale calculations alone do not supply cancellation.
2. WindowEstimate in AssembleCut. Identify the retained first-hit sums with the two direct word totals, then bound the two omitted length tails. The finite estimate uses 1.5 r^(−5) per level. This tighter budget requires using slack in the paper's block estimates. The other 0.5 r^(−5) per level pays for convergence of the completed masses.

The candidate uses sections 21.4–21.5 of the project note CollatzNaturalClock_B-TIER.txt. A native work check covers only the specific declarations that finish on the worker.
