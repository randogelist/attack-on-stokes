# CX_CUT_UNCONDITIONAL

[The frozen statement](CX_CUT_UNCONDITIONAL.lean) · [E05](CX_CUT_UNCONDITIONAL/E05.lean) · [E06](CX_CUT_UNCONDITIONAL/E06.lean) · [E07](CX_CUT_UNCONDITIONAL/E07.lean) · [Arithmetic derivations](Arithmetic.md)

The first standalone work target is `+CX_CUT_UNCONDITIONAL.E05:leanArts` in package `CX_CUT_UNCONDITIONAL`. The theorem is `CutConstruction.CX_CUT_E05`. It asserts equality of the two registry sums for every index below 290 and every odd index. Its only package imports are the statement, the registry proof and the concrete definitions. The other six proofs and the combined reduction are outside the E05 build.

The standalone target `+CX_CUT_UNCONDITIONAL.E06:leanArts` imports the E05 definitions and proof, and targets the sixth clause in `CutConstruction.CX_CUT_E06`. The proposed stronger intermediate result `registry_difference_41` bounds the difference by $41m^3$ throughout $1\le m\le29869$. The direct proof has no external arithmetic hypothesis. The other five clauses and the combined reduction are outside the E06 build.

## Direct E06 argument

The digit list has length at least two. The pairing function satisfies $\mathrm{pair}(a,b)\ge b^2+a$, and an atom has cost at least three. The three nested pairings give lower bounds of $4$, $19$ and $361$. Only even slots $j\ge724$ can change with the registry. The map $j\mapsto k=m/j$ injects the relevant divisors into $[1,41]$.

Write $P_k(x)=\mathrm{lag}(k,x)$ and $L_j=P_{j+1}-P_j$. Pascal's identity gives $L_j'=-P_j$. Telescoping yields
$$
\frac{d}{dx}\left(e^{-x}\sum_{j<k}L_j(x)^2\right)=-e^{-x}P_k(x)^2.
$$
Since $P_j(0)=j$, the energy at zero is $k$. Cauchy–Schwarz gives $P_k(x)^2\le k^2e^x$ for $x\ge0$. At $x=13\log n$ this cancels the factor $\sqrt n/n^7$ from the normalized Euler coefficient. Each remaining term is at most $k\log n\le k^2$ in absolute value. The number of retained indices is at most $(49/30)^k$, since $3^4\,30^9\le49^9$.

Including the pole correction gives a bound of $(13k^2+4)(49/30)^k\le22000(49/30)^k$ for a normalized row. For each of the 41 cofactors, the Lean proof uses the integer comparison $44000\,49^k<(724k)^3 30^k$. Each difference contributes at most $m^3$. The independent script `checks/E06.cjs` checks the same constants.

## Standalone E07 argument

The work target `+CX_CUT_UNCONDITIONAL.E07:leanArts` checks `CutConstruction.CX_CUT_E07`. It keeps all coefficients, the strict prime cutoff and the full range $k\ge100$ of the frozen statement. It uses no project conjecture. Native verification is tracked by request and source revision.

For $L=\log p$, write $g(z)=\exp(-13Lz/(1-z))$, $s=7+13z/(1-z)$ and $T=(1-z)/z$. On the circle of radius $6/7$, expand $z^{-k}=(1+T)^k$. Integrating the derivatives of $T^{j+1}g$ evaluates the resulting finite sum as the Laguerre polynomial. Integrating the derivative of $-42Lg/(kz^k)$ turns the filtered coefficient into the contour integral of $Ls(s-1)g/z^{k+1}$.

The angular bound uses $d=\Re(s)-1$. For $d\le3$ the amplitude $|s(s-1)|$ is at most $(883/20)|d'|$. On the remaining arc $L|s(s-1)|e^{-Ld}\le1/10$ for $L\ge4$. The variation of $e^{-Ld}$ on the two semicircles is at most two, giving a mean bounded by $71/5$. The normalization contributes $13/42$, so the resulting constant is below $22/5$.

The arithmetic proof counts roots over the prime field and bounds the weighted Mangoldt sum by comparing factorials. Finite partial summation gives the reciprocal-prime estimate with correction $3/(2\log k)$. The largest retained index has logarithm at most $k/2$ for these orders. The file `checks/E07.cjs` checks the rational constants independently.

## Original reductions

The file CX_CUT_UNCONDITIONAL.lean reproduces the supplied E01–E07 statement. The target is the proposition in that file. The final theorem name remains reserved until a complete proof is available.

**Status.** Static Lean sources for the project environment, plus independent integer checks. Native results must be checked against the particular source revision and work request. The assembly file is CX_CUT_UNCONDITIONAL/main.lean. It contains a proposed equivalence and sufficient implications. They do not prove the final proposition by themselves.

## What the proof needs

The main equivalence is CX_CUT_UNCONDITIONAL_iff_reduced. Its right side is a conjunction of five statements.

| Frozen clause | Work retained |
|---|---|
| E01 | AbsolutePrefix coreRows through 115 |
| E02 | AbsolutePrefix (UniversalRows ∅) through 115. The ordinary core has different indices. |
| E03 | MonicBelow100 covers orders 1–99. E07 covers 100–130 using the integer bounds. |
| E04 | E03 at [-2,0,0] covers 1–130. E07 and cost 252 cover 131–144. |
| E05 | The direct proof candidate is CX_CUT_E05. The stronger lemma registryTotal_eq_below724 is separate. |
| E06 | The standalone E06 proof supplies this clause directly. The original equivalence retains SparseDifferenceTarget. |
| E07 | MonicBoundTarget, with the same unrestricted range and a reassociation of the factors. |

CX_CUT_UNCONDITIONAL_of_estimates gives a sufficient version replacing MonicBelow100 and SparseDifferenceTarget with elementary estimates. The underlying estimates still need Lean proofs. Arithmetic.md gives the original paper derivations and the prefix trace computation. The direct E06 argument above bypasses both SparseDifferenceTarget and Local41.

## Exact restriction of the relevant indices

The encoded list has length $2^h+1$ at selection order $h$. This order and the later moment order $k=m/j$ play different roles. Mathlib encodes a nonempty list as one plus the natural pairing of the head and tail codes. The pair is at least the square of its right input. A list of length at least three has code at least five. If $h\ge1$, the three further pairings give a code of at least $5^8=390625$. The corresponding even slot $j=2(1+\mathrm{code})$ exceeds the range in E06.

At $h=0$ the two digits are zero because the Laguerre sum is empty. The list [0,0] has code 2. A registered atom has cost $C\ge3$, and the code is at least $(C^2+C)^2$. Thus $j\le29869$ forces $C\le10$. The eight costs and two pole flags give the 16 slots in Spine/Sparse.lean. None is claimed occupied. The arithmetic check finds exactly 155 positive indices at most 29,869 divisible by such a slot. Each admits at most one possible slot and the largest cofactor is 41. All other 29,714 indices give identical totals for every registry. The original E05 statement remains unchanged.

## Alternative estimate via Local41

The sufficient predicate Local41 concerns one normalized row at a time. On every listed slot, pick returns either an atom or the rational fallback. Both have normalized coefficients bounded by $\sqrt n\log n$ for $n\ge2$. For atoms this uses the local bound on every Euler root, uniqueness of the prime power representation, and degree at most the cost. The fallback satisfies the same estimate immediately.

Write $s(z)=7+13z/(1-z)$. As in Arithmetic.md, $13n^{-7}P_k(13\log n)$ is the coefficient of $z^k$ in $zs'(z)n^{-s(z)}$. On $|z|=3/5$, the real part of $s$ is at least $17/8$ and $|zs'(z)|\le195/4$. Cauchy's bound gives
$$
 |13 n^{-7}P_k(13\log n)|\le\frac{195}{4}(5/3)^k n^{-17/8}.
$$
The inequality $\log n\le\sqrt n$ follows by maximizing $t e^{-t/2}$ at $t=2$. Thus the normalized sum is at most
$$
 \frac{195}{4}(5/3)^k\sum_{n\ge2}n^{-9/8}
 \le390(5/3)^k
$$
by integration from one. The pole correction contributes at most $4(5/3)^k$. This gives Local41. No prime estimate or angular integration is needed for this part.

For $1\le k\le41$ the integer inequality $16\cdot788\cdot5^k<(724k)^3 3^k$ holds. Every contributing $j$ is at least 724, so each normalized row difference is at most $m^3/16$. Summing over at most 16 slots gives $m^3$, sufficient for both thresholds of E06. The Lean reduction uses this count of 16 and does not depend on the sharper observation that the sets of multiples are disjoint in this range.

## Evidence and dependencies

The checks folder holds independent arithmetic programs. The slot computation finds 155 possible indices, the scalar comparisons check the budgets, and the level-one trace computation uses exact integer arithmetic with GMP. No log or external result is imported into Lean.

The project pins Lean 4.33.0 and requires the repository's NativeMathlib433 package. UniversalRows.lean groups the frozen arithmetic definitions under their original names. The analytic URH assembly and the separate cubic conjecture are outside this package. The stronger lower cutoff and sparse E06 reduction are in Spine/Sparse.lean. They do not change the E05 statement.
