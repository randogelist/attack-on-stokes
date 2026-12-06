# Prime-local arithmetic of the actual reciprocal-cube roots

Branch: main  
Target: B-Tier  
Date: 2026-12-06

## Status and scope

This is a new paper derivation for the **unchanged actual determinant
roots**. It uses their finite reciprocal-cube annihilation equations,
not an irrationality premise or the desired cofinal residue condition.
It supplies all-order prime-local congruences, including a reflection
law between two different orders. It does **not** close the cofinal
factorial-residue obligation.

The elementary results below have complete finite proofs. The two
Bernoulli refinements additionally use the stated standard finite
harmonic congruences from the cited research paper. Exact Python checks
against the archived roots through order 80 are corroborating evidence,
not Lean or native certificates. No Lean, Lake, kernel audit, native
worker, CI/GitHub state check, or hashing was performed for this note.

## 1. Definitions

Write

\[
H_i=\sum_{a=1}^{i}a^{-3},\qquad
r_n=\operatorname{determinantRoot}(3,n).
\]

Choose a primitive integer reciprocal-cube annihilator
\(c=(c_0,\ldots,c_n)\), so that

\[
\gcd(c_0,\ldots,c_n)=1,\qquad
\sum_{i=0}^n\frac{c_i}{(i+j+1)^3}=0
\quad(0\le j<n).
\]

The established finite algebra gives

\[
S=\sum_i c_i\ne0,\qquad r_n=\frac{\sum_i c_iH_i}{S}.
\]

For a prime \(p\), let \(R=\mathbb Z_{(p)}\), the rational numbers
whose reduced denominators are prime to \(p\). Congruences are in this
local ring; equivalently, \(x\equiv y\pmod {p^a}\) means
\(v_p(x-y)\ge a\). We put \(v_p(0)=+\infty\).

## 2. A prime immediately above the order

### Theorem 1

For every prime \(p\), the reduced denominator of \(r_{p-1}\) is prime
to \(p\), and its reduced numerator is divisible by \(p^3\):

\[
\boxed{r_{p-1}\in p^3R.}
\]

**Proof.** Set \(n=p-1\). For each \(1\le i\le p-1\), choose the row
\(j=p-1-i\). Its term with index \(i\) has denominator \(p^3\).
Every other denominator is a cube of an integer between 1 and
\(2p-2\), different from \(p\), and is therefore a unit in \(R\).
Multiplying this row by \(p^3\) shows that \(c_i\in p^3R\).
Since \(c_i\) is an integer, \(p^3\mid c_i\).

Primitivity now forces \(c_0\) to be a \(p\)-unit. Consequently
\(S\equiv c_0\pmod {p^3}\) is a unit. Each \(H_i\), for \(i<p\),
belongs to \(R\), and every term of the harmonic readout is a
multiple of \(p^3\). Division by the unit \(S\) proves the claim. ∎

### A stronger elementary congruence

For odd \(p\), put \(H^{(a)}=\sum_{i=1}^{p-1}i^{-a}\). Then

\[
\boxed{\frac{r_{p-1}}{p^3}
\equiv\frac{(H^{(3)})^2+H^{(6)}}2\pmod p.}
\]

Indeed, divide the same annihilation row by the unit \(c_0\) and set
\(x_i=c_i/c_0\). Since every \(x_i\in p^3R\), the exact row gives

\[
x_i=-\frac{p^3}{(p-i)^3}
-p^3\sum_{\substack{1\le k<p\\k\ne i}}
\frac{x_k}{(p+k-i)^3}
\equiv-\frac{p^3}{(p-i)^3}\pmod {p^6}.
\]

Normalization changes the harmonic readout only by \(O(p^6)\), so

\[
\boxed{r_{p-1}\equiv
-p^3\sum_{i=1}^{p-1}\frac{H_i}{(p-i)^3}\pmod {p^6}.}\tag{2.1}
\]

Reducing after division by \(p^3\) gives
\(\sum_i H_i/i^3\). Splitting the square of \(H^{(3)}\) into its
two strict triangles and diagonal gives the displayed formula.

The elementary finite-field power-sum identity says
\(H^{(a)}\equiv0\pmod p\) unless \(p-1\mid a\), in which case
\(H^{(a)}\equiv-1\pmod p\). It follows that

\[
\boxed{v_p(r_{p-1})\ge4\quad(p\ge5,\ p\ne7).}
\]

At \(p=3,7\), the displayed residue is \(-1/2\), a unit, so
\(v_p(r_{p-1})=3\). At \(p=2\), \(r_1=8/7\) also has valuation 3.
No assertion of exact valuation 4 is made for every other prime.

## 3. At a prime order, the denominator has a forced prime power

### Theorem 2

For every odd prime \(p\),

\[
\boxed{v_p(r_p)=-3-v_p(7).}
\]

Thus the reduced denominator contains **exactly** \(p^3\) for
\(p\ne7\), and **exactly** \(7^4\) for \(p=7\).

**Proof.** Now take \(n=p\). For rows \(0\le j\le p-2\), the only
denominator divisible by \(p\) is at \(i=p-1-j\). As before,

\[
p^3\mid c_i\qquad(1\le i\le p-1).
\]

The final row is

\[
\frac{c_0}{p^3}+\frac{c_p}{(2p)^3}
+\sum_{i=1}^{p-1}\frac{c_i}{(p+i)^3}=0.
\]

Since \(p\) is odd, 8 is a unit. Multiplication by \(8p^3\) gives

\[
c_p+8c_0\in p^6R\cap\mathbb Z=p^6\mathbb Z.
\]

Primitivity forces \(c_0\) to be a unit, and then \(c_p\) is also a
unit. Therefore

\[
S=-7c_0+p^3z\quad(z\in\mathbb Z),
\qquad v_p(S)=v_p(7).
\]

In the harmonic readout, \(H_i\in R\) for \(i<p\), whereas
\(H_p=p^{-3}+H_{p-1}\). Thus

\[
p^3\sum_i c_iH_i\equiv c_p\pmod {p^3}
\]

is a unit. The readout has valuation \(-3\), and division by \(S\)
proves the exact result. ∎

An immediate consequence for the actual displacement is

\[
\boxed{v_p(r_p-r_{p-1})=-3-v_p(7)\quad(p\text{ odd}).}
\]

This uses two quantities of unequal valuations, so there is no possible
cancellation at the lowest valuation. It is an exact arithmetic
constraint on the consecutive-root step, not a bound for its real size.

## 4. Two Bernoulli refinements

For every prime \(p>7\), the finite rows imply

\[
\boxed{r_{p-1}\equiv\frac{108}{7}p^4B_{p-7}\pmod {p^5},}\tag{4.1}
\]

\[
\boxed{r_p\equiv\frac8{7p^3}
-\frac{288}{49}p^2B_{p-5}\pmod {p^3}.}\tag{4.2}
\]

Here \(B_j\) denotes the ordinary Bernoulli number with \(B_1=-1/2\).
Their indicated indices have denominators prime to \(p\).

The only cited inputs are the following standard finite congruences:

\[
H^{(4)}\equiv\frac45pB_{p-5}\pmod {p^2},\qquad
H^{(6)}\equiv\frac67pB_{p-7}\pmod {p^2},
\]

\[
H_{p-1}(3,4):=\sum_{1\le a<b<p}a^{-3}b^{-4}
\equiv5B_{p-7}\pmod p.
\]

These are stated, with the ascending-index convention used here, on
page 2 and in section 3(ii), page 13, of
[Hessami Pilehrood, Hessami Pilehrood, and Tauraso,
arXiv:1206.0407](https://arxiv.org/pdf/1206.0407).
No irrationality theorem is an input.

**Derivation of (4.1).** Expanding (2.1) one further power gives

\[
\frac{r_{p-1}}{p^3}\equiv
\sum_i\frac{H_i}{i^3}
+3p\sum_i\frac{H_i}{i^4}\pmod {p^2}.
\]

The first sum is \(((H^{(3)})^2+H^{(6)})/2\). The second is
\(H_{p-1}(3,4)+H^{(7)}\). Finite-field power sums give
\(H^{(3)},H^{(7)}\equiv0\pmod p\). Substitution therefore gives
\((3/7+15)pB_{p-7}=(108/7)pB_{p-7}\), as required.

**Derivation of (4.2).** At order \(p\), put
\(x_i=c_i/c_0\) for \(1\le i<p\), \(y=c_p/c_0\), and
\(C=\sum_{i=1}^{p-1}x_i\). The proof of Theorem 2 gives
\(y=-8+O(p^6)\) and

\[
x_i=-p^3\left((p-i)^{-3}-8(2p-i)^{-3}\right)+O(p^6).
\]

Consequently

\[
C/p^3\equiv7H^{(3)}-24pH^{(4)}+48p^2H^{(5)}\pmod {p^3}.
\]

The readout is
\(r_p=(y/p^3+yH^{(3)}+\sum_i x_iH_i)/(1+y+C)\). Since 7 is
a unit and \(\sum_i x_iH_i\in p^3R\), expansion gives

\[
r_p-\frac8{7p^3}\equiv
\frac8{49}\left(14H^{(3)}-24pH^{(4)}+48p^2H^{(5)}\right)
\pmod {p^3}.
\]

Reflection \(i\mapsto p-i\) gives
\(2H^{(3)}\equiv-3pH^{(4)}-6p^2H^{(5)}\pmod {p^3}\).
Since \(H^{(5)}\equiv0\pmod p\), the parentheses reduce to
\(-45pH^{(4)}\). Substituting its congruence proves (4.2).

Formula (4.1) explains why exact valuation 4 cannot be inferred merely
from the first numerical examples: it additionally depends on whether
\(B_{p-7}\) vanishes modulo \(p\).

## 5. A reflection law for arbitrary lower orders

This result transfers actual determinant arithmetic, including some
denominator factors, between two different orders.

Let

\[
A_j=\left((i+a+1)^{-3}\right)_{0\le a<j,\ 0\le i\le j},
\quad d_{j,i}=(-1)^{j+i}\det A_j^{(i)}.
\]

Use the unscaled rational cofactors in this section, and put

\[
S_j=\sum_i d_{j,i}=\det G_j,\qquad
N_j=\sum_i d_{j,i}H_i=S_jr_j.
\]

At order zero these mean \(S_0=1,N_0=0\).

### Theorem 3

For a prime \(p\), choose \(0\le m\le(p-1)/2\), and set
\(n=p-m-1\), \(q=n-m\),
\(\sigma=(-1)^{q(q+1)/2}\). Both scaled quantities below lie in \(R\),
and

\[
\boxed{p^{3q}(S_n,N_n)\equiv\sigma(S_m,N_m)\pmod {p^3}.}\tag{5.1}
\]

**Proof.** Multiply rows \(m,\ldots,n-1\) of \(A_n\) by \(p^3\).
The first \(m\) rows have denominators at most \(n+m=p-1\), so
they are already integral over \(R\). In each scaled remaining row
\(a\), the sole denominator divisible by \(p\) is at
\(i=p-1-a\). It becomes 1. All other entries become multiples of
\(p^3\). Partition columns as \(0,\ldots,m\) and \(m+1,\ldots,n\).
Modulo \(p^3\), the resulting rectangular matrix is

\[
\begin{pmatrix}A_m&E\\0&J_q\end{pmatrix},
\]

where \(J_q\) is the antiidentity permutation matrix.

Deleting a low column gives its order-\(m\) cofactor times
\((-1)^q\det J_q=\sigma\); deleting a high column gives zero modulo
\(p^3\), since the lower block then has too few high columns.
Every cofactor was multiplied by \(p^{3q}\). Finally sum the cofactors,
and then sum them weighted by \(H_i\in R\), to get (5.1). ∎

Consequences include:

- If \(v_p(S_m)=0\), then \(r_n\equiv r_m\pmod {p^3}\).
- If \(v_p(S_m)=s<3\) and \(v_p(N_m)=a<3\), then
  \(v_p(r_n)=a-s\).
- In particular, if \(N_m\) is a unit and \(s=1\) or 2, the
  reduced denominator of \(r_n\) contains exactly \(p^s\). The
  difference satisfies \(v_p(r_n-r_m)\ge3-2s\).

For example,

\[
S_2=\frac{4105}{373248},\qquad
N_2=\frac{4887}{373248}.
\]

Take \(p=821,m=2,n=818\). Since \(4105=5\cdot821\), while 4887
and 373248 are prime to 821, the actual reduced denominator at order
818 contains **exactly one factor of 821**. This prediction requires
no order-818 determinant computation.

## 6. Bounded exact checks

The existing raw archive
`/workspace/scratch/d6f3eca2befb/zeta3_arithmetic_probe.json`
was read without modification. All checks used exact integers and
`fractions.Fraction`; no numerical zeta value was supplied.

- Theorem 1 and Theorem 2 were checked at every prime in the archive's
  range, and the predicted consecutive-step valuations agreed.
- Both Bernoulli refinements were checked at all 18 primes
  \(11\le p\le79\). Bernoulli numbers were generated by their exact
  finite rational recurrence.
- A separate symmetric Bareiss calculation of \(S_m=\det G_m\) for
  \(0\le m\le39\) supplied the lower-order slopes for Theorem 3.
  Every division was checked to have zero remainder. The archived
  roots satisfied all 378 applicable unit-slope comparisons modulo
  \(p^3\).

The six nonunit-slope cases in that comparison range were:

| p | Lower order m | Reflected order n | v_p(S_m) | v_p(N_m) | v_p(r_n) |
|---:|---:|---:|---:|---:|---:|
| 7 | 1 | 5 | 1 | 0 | -1 |
| 11 | 4 | 6 | 1 | 0 | -1 |
| 31 | 6 | 24 | 1 | 0 | -1 |
| 47 | 12 | 34 | 1 | 0 | -1 |
| 61 | 28 | 32 | 1 | 0 | -1 |
| 73 | 13 | 59 | 1 | 0 | -1 |

These computations validate the derived formulas on bounded data.
They are not the justification for the all-order statements, whose
proofs are given above.

## 7. Why these results do not yet imply factorial-residue avoidance

At a prime order \(p\), Theorem 2 determines one prime-power part of
the reduced denominator. It does not bound the remaining factor. At
order \(p-1\), Theorem 1 constrains the numerator at \(p\), while the
denominator remains an unrestricted \(p\)-unit. Neither fact bounds
the distance of
\(k!(r_n+1/((n+1)^2(n+2)^2))\) from the next real integer.

There is a rigorous obstruction to inferring irrationality from these
prime-local conditions plus the existing real enclosure alone.
For any rational target \(x\), define

\[
I_n=\left(x-\frac1{n^2(n+1)^2},
          x-\frac1{(n+1)^2(n+2)^2}\right).
\]

Every nonempty real interval contains a rational in any prescribed
congruence class \(\rho+p^aR\). To see this, choose arbitrarily large
positive integers \(d\) prime to \(p\); the numbers
\(\rho+p^a t/d\), \(t\in\mathbb Z\), have real mesh \(p^a/d\),
which tends to zero. This applies also to congruence classes with a
fixed negative valuation in the base point \(\rho\).

Consequently one can choose rational \(q_n\in I_n\) satisfying all
the prime-order conditions in Theorems 1 and 2, and even refinements
(4.1)--(4.2). The applicable prime-order and prime-minus-one-order
conditions do not conflict: after the separately handled small
orders, those indices have opposite parity. Such a sequence is
automatically strictly increasing, since the right endpoint of
\(I_n\) equals the left endpoint of \(I_{n+1}\), and it converges to
the rational \(x\) with the same strict quartic error enclosure.

This counterexample is expressly **not** a model of every cube
annihilation row or of Theorem 3's full inter-order transfer. It proves
the precise limited claim: the new prime-order congruences and the
analytic bounds, by themselves, cannot force cofinal shifted-check
success. To use the full reflection law, one still needs quantitative
control of all remaining prime factors, or a direct argument about
the complete factorial residue. No such all-order conclusion is
established here.

## 8. Concrete next formal or arithmetic seams

Theorem 1 and Theorem 2 are the smallest finite formalization targets:
their proofs need only a primitive integer coefficient vector, the
existing cube-row/readout identities, local denominator clearing, and
primitivity. The Bernoulli refinements can remain a separate paper
result; they are not needed for those elementary valuation theorems.

Theorem 3 is a useful exact transfer rule for investigating denominator
factors. Its exceptional case is explicit: when the lower-order slope
has valuation at least 3, a congruence modulo \(p^3\) does not determine
the reflected valuation. Even away from that case, the rule does not
provide the missing global height bound or the required real residue
location.
