# Retained prefix calculation for NC113

This directory contains a native work candidate for the one-site B=0 application. The target density and the site from `Difference.main` are unchanged.

## Weighted collision estimate

`Spine/Prefix.lean` states `nc114_words` for fair words of both lengths at the ranks used by the comparison. The only restrictions on the extra prefix filter are those enforced in the definition of `keptMass`. At each count a permutation of the residue ring allows the offset to be rescaled by a unit.

Write Z for the integer offset divided by two to the word length. Let Mₙ(x) be the expectation of min(Z,x) under n fair bits. Splitting at one bit gives

    4 Mₙ₊₁(x) = Mₙ(2x) + 3 Mₙ((2x−1)/3) + 1     for x ≥ 1/2.

Use C(x) = 4 log((x+2)/2). For 0 ≤ x ≤ 1/2 the trivial bound x suffices. For larger x put y=(x+2)/2, A=(x+1)/y and B=(2x+5)/(6y). Then A+6B=6. Applying log u ≤ u/v+v−2 with v=3/2 and v=3/4 respectively gives log A + 3 log B ≤ −1/4. Thus C obeys the required induction inequality. Substituting x=exp(9a/2) for a≥1 gives the bound 18a for the truncated first moment.

The shifted second moment of the remaining n bits about an arbitrary centre follows by the binary word recursion. Conditional on the early 2j bits the expected weight is at most 1.52. The arithmetic in `Scale` supplies 50(j+1)² ≤ s and 3^q ≤ 2^l for the relevant ranks. `Fair` indexes only the pairs with positive mass and proves that total count and integer offset together identify the pair. Applying the ordered collision estimate gives NC114 for this prefix law. The reciprocal sum follows by comparing each off-centre term to the adjacent arctangent increment.

## Unresolved application

`Words.main` uses `Cuts (stopped Difference.site)`. At distinct nearby ranks one must still split the actual stopped process at the h-th odd move, establish the length window, bound its densities and omitted tails, and supply the translated suffixes with NC111 decay on the surviving frequencies. The projection formula for these data must agree with the difference of the two stopped masses to within 4 exp(−5x). The diagonal ranks require no data. No claim of unconditional positivity at the explicit level or of native success is made.
