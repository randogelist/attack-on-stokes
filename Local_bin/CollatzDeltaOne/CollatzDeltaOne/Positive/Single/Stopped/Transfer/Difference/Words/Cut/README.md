# A first-hit construction for Cuts

The file main.lean gives a conditional work target for the fixed site chosen by Difference. The two premises are LargeDecay and EdgeCounts Difference.site. Neither is asserted as an axiom. The intended unconditional endpoint is still Cuts (stopped Difference.site).

## What the modules establish

- Coarsen removes words below a common terminal count t with total payment at most 6^t (3/4)^N. Each other eligible word has exactly one lift among the 3^(t−r) lifts of a class. Taking limits gives exact averaging at every lower rank.
- Window, Outer and SurvivalRisk choose all lengths in the central interval of radius ceil(120 sqrt(r log r)) pairs about h = floor(.805r). Each length carries the actual first-hit weights. The offset is at most (25/4) 2^ℓ, which controls each residue density by 8. The continuation credit bounds the total mean by 1.001 times the stopped mass at h.
- Split, Primitive and Coarse expand the word offsets and project the resulting density. A retained character of order 3^j leaves order 3^(j−b) after the count b. The count cutoff gives j−b ≥ .031r, with strict slack in the logarithmic comparison.
- CountTail, OffsetTail and Discard bound the removed prefix mass. In particular P(Z_n > x) ≤ 4/(x+2) follows by splitting the first inverse bit. At threshold x=2^(2j)/3^b, put u=(7/4)^b/2^j. Since xu²≥1, the tail is at most 2u. Summing over the early bits gives 2(121/128)^j. This avoids a separate weight exception for the increment.
- RowsAt and AssembleCut align the pair tests and give the proposed witnesses at a common horizon. Both levels reduce the offsets of the same words. The two estimates below suffice for the original CutAt error of 4 exp(−5 log r).
- Join, Boundary, Transport, Payment and Edges expand the three blocks back into a full word. A hard terminal congruence test lies between the completed and unfinished masses and has the same limit. Summing over the interval of first-hit lengths telescopes. The early and late omissions are nonnegative, so the difference of the two rank omissions costs at most their maximum.
- NC113 takes the limit using a diameter tending to zero. It gives the intercept-zero conclusion for x ≥ log Q, with any nonnegative upper envelope E from x−.22 onward. It makes no claim for the other intercept or the wider onset in the paper.

## Remaining mathematical work

1. LargeDecay in Phase. Prove the eventual primitive Fourier bound for the translated pair tests when log j > 10. The two-bit recursion gives one common continuation for the two singleton phases. The unit norm bound covers the initial ranks and nc111_of_large specializes the estimate. The allowance of arbitrary positive ε accounts for finite horizons. The order and scale calculations alone do not supply cancellation.
2. EdgeCounts in Edges. Bound the exact legal and pair-safe payment of the high count at the left edge and the low count at the right edge, each by r^(−5) at either rank. Their sum costs at most 2 r^(−5) per rank. Since the omissions enter the comparison with opposite signs, 2 r^(−5) remains for the two finite-horizon limits combined. The earlier WindowEstimate route remains available separately.

The candidate uses sections 21.4–21.5 of the project note CollatzNaturalClock_B-TIER.txt. A native work check covers only the specific declarations that finish on the worker.
