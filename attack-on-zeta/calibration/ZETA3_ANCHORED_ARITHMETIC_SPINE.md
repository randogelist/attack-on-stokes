# Zeta(3): anchored arithmetic continuation

Branch: main. Target: B-Tier. Date: 2026-12-06.
Assigned native workers: E3 and E4.

The independent irrationality target remains open. This continuation adds
an actual three-order rational family, a paper prime-dilation theorem, and
structural limits on fixed-order cancellation. It extends the
[cube-structure spine](ZETA3_CUBE_STRUCTURE_SPINE.md) without changing the
original reciprocal-cube determinant roots.

## Independent edges before the bridge

The two new edges were constructed and independently reviewed first. Both
were then submitted in one immutable scheduler publication to E3 and E4.

| Edge | Module | Accepted content |
|---|---|---|
| E9 | `Zeta3PrimePoleCancellationEdge` | Rational local-integrality closure, exact two-anchor pole cancellation, and a residual receiver with explicit hypotheses |
| E10 | `Zeta3RichardsonContractionEdge` | Actual Richardson error contraction by 71/100 under doubling and exact fixed-anchor bounds |

Checked source: `1b2d4892b8adcbb8584821b12b0e814cf3aba819`.
Target: `+OddZetaConditional.Zeta3AnchoredArithmeticEdgesWorkCheck:leanArts`.
Scheduler: `e06e0b18ae1daf0ff2ed871bf6746b45d16aa9bd`.
Run: `47670023928`, attempt 1.

| Worker | Job | Native result |
|---|---|---|
| E3 | [146146798285](https://github.com/randogelist/test/actions/runs/47670023928/job/146146798285) | build exit 0 |
| E4 | [146146798423](https://github.com/randogelist/test/actions/runs/47670023928/job/146146798423) | build exit 0 |

Both workers actually built both new edge modules and their WorkChecks.
Their recorded native build intervals overlap by 31.607 seconds. Each
worker reported thirteen declarations using only `propext`,
`Classical.choice`, and `Quot.sound`.

The [edge receipt](ZETA3_ANCHORED_ARITHMETIC_EDGES_DUAL_NATIVE_PASS.json)
retains the exact requests, running and terminal observations, source,
target, and axiom diagnostics. The B9 construction gate opened only after
both matching terminal passes had been observed.

## B9: actual anchored family

**B9: `!=!` — DUAL_NATIVE_WORK_PASS.**

Checked source: `f577722ab37e855c7fd120be244b2639c00508a4`.
Target: `+OddZetaConditional.Zeta3AnchoredArithmeticBridgeWorkCheck:leanArts`.
Scheduler: `2d8614ef3d8cead39c108bf4d224c7504f558a9c`.
Run: `47671186773`, attempt 1.

| Worker | Job | Native result |
|---|---|---|
| E3 | [146150496586](https://github.com/randogelist/test/actions/runs/47671186773/job/146150496586) | build exit 0 |
| E4 | [146150496553](https://github.com/randogelist/test/actions/runs/47671186773/job/146150496553) | build exit 0 |

Both workers actually built the new bridge in 23 seconds and its WorkCheck
in 2.3 seconds. Their recorded native build intervals overlap by 27.384
seconds. Each worker reported all ten declarations using only `propext`,
`Classical.choice`, and `Quot.sound`.

The [B9 receipt](ZETA3_ANCHORED_ARITHMETIC_BRIDGE_DUAL_NATIVE_PASS.json)
retains the exact requests, prerequisite evidence, running and terminal
observations, and declaration reports. The named bridge marker applies
only to the following checked scope; it does not close irrationality.
The tracked continuation now has ten named edges and nine named bridges
across this map and its two predecessors.

Write

\[
R_n=\frac{16r_{2n}-r_n}{15},\qquad
A=R_1=\frac{514504}{431025},\quad B=R_2,\quad D=B-A>0.
\]

The new rational readout is

\[
\boxed{T_n=\frac{B R_n-A R_{2n}}D.}
\]

The checked bridge connects E9, E10, and the already accepted B8. Its
ten WorkCheck declarations cover the real cast, the exact value T_1=0,
the error identity, its comparison with the positive Richardson error,
the two strict quintic bounds, the raw three-order representation, the
three fixed-weight identities, and the conditional arithmetic receiver.

The actual analytic claims are

\[
0<\zeta(3)-R_n<\zeta(3)-T_n,
\qquad
\boxed{\frac1{540n^5}<\zeta(3)-T_n<\frac{600}{n^5}}
\quad(n\ge1).
\]

Thus T_n has a larger real error than R_n. Its purpose is the additional
arithmetic cancellation, not improved numerical accuracy.

The fixed raw-order coefficients are

\[
c_1=-\frac B{15D},\qquad
c_2=\frac{16B+A}{15D},\qquad
c_4=-\frac{16A}{15D}.
\]

They satisfy

\[
\sum c_m=1,\qquad \sum c_m/m^4=0,\qquad \sum c_mr_m=0.
\]

The final Lean arithmetic declaration explicitly requires local
integrality of A, B, D^{-1}, and both actual residuals

\[
\frac{p^3R_p-A}{p^3},\qquad
\frac{p^3R_{2p}-B}{p^3}.
\]

It then concludes p does not divide den(T_p). These premises are visible
in the theorem type. The declaration does not itself prove the actual
cube-dilation theorem or the residual hypotheses.

```mermaid
flowchart TD
  B8["B8: positive Richardson bounds"] --> E10["E10: actual contraction"]
  E10 --> B9["B9: anchored family"]
  E9["E9: rational cancellation"] --> B9
  B8 --> B9
  B9 --> P["Paper: prime integrality"]
  D["Paper: cube dilation"] --> P
  B9 --> G["Open: subquintic denominator"]
  P --> G
```

The diagram records mathematical dependencies. The paper node is not a
new native admission, and its arrow to the open frontier is not a proof
of the missing denominator bound.

## Actual arithmetic dilation: paper status

The independently reviewed
[cube-dilation proof](ZETA3_CUBE_DILATION_ANCHORED_FAMILY.md) establishes,
for every fixed m and all primes outside an explicit finite set,

\[
p_{mp}(X)\equiv p_m(X^p)\pmod {p^3},\qquad
p^3r_{mp}\equiv r_m\pmod {p^3}
\quad\text{in }\mathbb Z_{(p)}.
\]

This is an all-prime structural argument. Scaling the cube-moment rows
by p^3 and grouping complementary residue classes exposes small blocks
from the order-m matrix. Invertibility of the full scaled normalization
matrix proves coefficient local integrality before reduction. The proof
then transfers the coefficient congruence to the harmonic readout.

Applying it at m=1,2,4 and using the zero-seed identity yields
p not dividing den(T_p) outside a fixed finite set. If
q_n=den(r_n), then for a fixed explicit integer C>0,

\[
\boxed{\operatorname{den}(T_p)\mid
\frac{C\operatorname{lcm}(q_p,q_{2p},q_{4p})}{p^3}.}
\]

The entire selected p^3 factor is removed. No bound on the other prime
factors follows, and this joint denominator also contains the order-4p
root. The actual matrix-dilation proof remains paper-only.

## Global limitation of a fixed filter

The [fixed-filter theorem](ZETA3_FIXED_FILTER_DILATION_LIMIT.md) considers
any fixed rational combination F_n=sum c_m r_(mn), with finitely many
positive multiplier indices and sum c_m=1. For each fixed k and every
prime outside explicit finite exceptions depending on k,

\[
F_{kp}-F_k/p^3\in\mathbb Z_{(p)},\qquad
p^{v_p(\operatorname{den}F_{kp})}
=\frac{p^3}{\gcd(p^3,|\operatorname{num}F_k|)}.
\]

Cancellation on infinitely many primes in that cofactor class is
equivalent to F_k=0. But F_k tends to zeta(3)>0, quantitatively with
|F_k-zeta(3)|<C_4/k^4. A fixed normalized filter therefore has only
finitely many cancelling cofactor classes.

For the actual anchored family, the paper proof further establishes
T_k=0 if and only if k=1. In particular, for every fixed k>=2,
v_p(den(T_(kp)))=3 for all but finitely many primes. The exception set
depends on k; this is not a uniform assertion for growing cofactors.
The resulting cubic lower bound does not exclude subquintic height.

## Other structural arithmetic results

The [Richardson denominator note](ZETA3_RICHARDSON_DENOMINATOR_OBSTRUCTION.md)
gives an exact reduced-denominator formula. Unequal odd-prime
valuations in the two source denominators survive with the larger
valuation. It also proves that the usual unreduced Richardson clearing
has cleared error greater than (21/50)n^4, so that normalization cannot
produce shrinking nonzero integer forms.

The [Euler normal-form note](ZETA3_EULER_ARITHMETIC_NORMAL_FORM.md) proves
the unique decomposition P=P(1)+(1-t)E^3R and identifies the exact tail-sum
denominators. The minimal universal clearer for all integer polynomials
of degree at most N is precisely lcm(1,...,N)^3. For a nonzero integer
polynomial of degree d and one sign on [0,1], universal clearing gives
the lower bound 2^d/(2048d^6). These statements do not exclude special
cancellation in a selected signed family.

The triple-ladder construction is identified as the classical confluent
type-II Jacobi-Pineiro family. No sufficient decay or nonvanishing theorem
for that alternative is claimed. The previously complete paired paper
argument likewise retains its classical Beukers/Rhin-Viola classification;
it does not close the independent determinant route.

### The selected-prime saving does not rescue universal clearing

There is a direct asymptotic corollary for the new anchored family. Choose
positive integers M_j clearing the coefficients of the normalized
polynomials p_j, and a fixed positive integer C clearing the three raw
weights. The harmonic readout gives
den(r_j) dividing M_j*ell_j^3. Consequently the positive integer

\[
D_n^*=C\ell_{4n}^3M_nM_{2n}M_{4n}
\]

clears T_n. At every good prime p, the paper dilation theorem gives
p not dividing den(T_p), while p^3 divides D_p^*. It follows that
den(T_p) also divides D_p^*/p^3.

The elementary lcm estimate ell_(4p)>=2^(4p-1) and the strict quintic
error lower bound now give

\[
\boxed{\frac{D_p^*}{p^3}\bigl(\zeta(3)-T_p\bigr)
>\frac{2^{12p-3}}{540p^8}\longrightarrow+\infty.}
\]

Indeed, all factors C and M_j are at least one, so the left side exceeds
ell_(4p)^3/(540p^8). This independently reviewed paper corollary holds for
every permitted choice of these coefficient clearers. It rules out this
specific unreduced multiplier after the selected saving. It supplies no
lower bound for the fully reduced denominator and does not exclude
additional cancellations of its other factors.

## Exact remaining frontier

For this new anchored family, write q_n^T=den(T_n). The two-sided quintic
bounds give, along any unbounded sequence of positive orders n_j,

\[
q_{n_j}^T(\zeta(3)-T_{n_j})\longrightarrow0
\quad\Longleftrightarrow\quad
q_{n_j}^T/n_j^5\longrightarrow0.
\]

Such a subsequence would produce the usual positive small-integer-form
contradiction under rationality. Its existence has not been proved.
Selected-prime integrality does not supply the missing total-height bound.
The original cofinal arithmetic certificate also remains open.

All native evidence here is intermediate work-check evidence. It is not
final certification, production dual admission, database admission, or
theorem-binary publication. The
[machine-readable continuation](ZETA3_ANCHORED_ARITHMETIC_ADMISSION_SPINE.json)
records the prerequisite order and the distinct paper/native scopes.
