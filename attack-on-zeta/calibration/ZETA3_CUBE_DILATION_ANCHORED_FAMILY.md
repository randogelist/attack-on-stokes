# Cube dilation and a positive anchored three-order family

Branch: main  
Target: B-Tier  
Date: 2026-12-06

## Status and principal results

This note proves two new paper results for the unchanged reciprocal-cube
determinant family. It introduces no irrationality assumption or desired
arithmetic certificate as a premise.

1. For each fixed order m, outside an explicitly specified finite set of
   primes, the actual normalized annihilator satisfies
   \[
   p_{mp}(X)\equiv p_m(X^p)\pmod {p^3}
   \]
   coefficientwise in the local ring of rational numbers whose denominators
   are prime to p. Consequently
   \[
   p^3r_{mp}\equiv r_m\pmod {p^3}.
   \]
2. A fixed combination of the three orders n, 2n, and 4n cancels both the
   leading real quartic error and this prime denominator pole. It is
   strictly below zeta(3), with error between 1/(540 n^5) and 600/n^5.
   At every prime outside a fixed finite set, its reduced denominator is
   prime to that prime.

The local-ring theorem and its specialization below are **paper proofs**,
not native-admitted Lean declarations. The existing cube-structure and
refined-enclosure bridges have dual intermediate native evidence at source
27cc8a46ca221e8a2264b669e6b19f20bec719fc. The rational Richardson endpoints
used here are the exact finite formulas in
[Zeta3RefinedRichardsonBridge.lean](../OddZetaConditional/Zeta3RefinedRichardsonBridge.lean).
Their worker evidence is maintained separately; no worker state was queried
while preparing this note.

Nothing below bounds the full remaining denominator by a subquintic
function. The original cofinal arithmetic obligation remains open.

## 1. Actual coefficients and the two finite determinants

Write
\[
H_i=\sum_{a=1}^i a^{-3},\qquad H_0=0,\qquad
r_n=\operatorname{determinantRoot}(3,n).
\]
Let
\[
p_n(X)=\sum_{i=0}^n d_{n,i}X^i
\]
be the unique normalized rational reciprocal-cube annihilator:
\[
\sum_{i=0}^n d_{n,i}=1,\qquad
\sum_{i=0}^n\frac{d_{n,i}}{(i+j+1)^3}=0
\quad(0\le j<n).
\tag{1.1}
\]
The existing exact readout identity is
\[
r_n=\sum_{i=0}^n d_{n,i}H_i.
\tag{1.2}
\]
These are the actual coefficients constructed in
[Zeta3AnnihilatorExistence.lean](../OddZetaConditional/Zeta3AnnihilatorExistence.lean),
with the readout identified with the actual determinant root. No alternate
polynomial sequence is selected in this note.

For m >= 1 define the rectangular cube matrix and its first square block by
\[
A_m=\left((i+j+1)^{-3}\right)_{\substack{0\le j<m\\0\le i\le m}},
\qquad
C_m=\left((i+j+1)^{-3}\right)_{0\le i,j<m}.
\]
Append the normalization row:
\[
B_m=\begin{pmatrix}A_m\\1\ \cdots\ 1\end{pmatrix},
\qquad
\Delta_m=\det C_m,\qquad S_m=\det B_m.
\tag{1.3}
\]
Both determinants are nonzero. The square cube matrix is positive
definite, and the normalization matrix is invertible by existence and
uniqueness of (1.1). Equivalently, S_m is the positive cube-difference
determinant in the
[global orthogonal-polynomial note](ZETA3_GLOBAL_ORTHOGONAL_ASYMPTOTIC_SPINE.md).
Only nonvanishing is needed below.

The coefficient vector is exactly
\[
d_m=B_m^{-1}e_m,
\tag{1.4}
\]
where e_m is zero in the m annihilation rows and one in the last row.
All denominators occurring in A_m have prime factors at most 2m.

## 2. The actual cube dilation theorem

For a prime p, let
\[
R=\mathbb Z_{(p)}
=\{a/b\in\mathbb Q:p\nmid b\text{ in lowest terms}\}.
\]
A unit of R is a rational number whose numerator and denominator are
both prime to p. Congruence modulo p^3 means difference in p^3 R.
No completion or p-adic limit is used.

### Theorem 2.1: coefficient and readout dilation

Fix m >= 1. Let p be a prime satisfying
\[
p>2m,\qquad \Delta_m\in R^\times,\qquad S_m\in R^\times.
\tag{2.1}
\]
Then every coefficient of p_(mp) belongs to R, and
\[
\boxed{
d_{mp,tp}\equiv d_{m,t}\pmod {p^3}\quad(0\le t\le m),\qquad
d_{mp,tp+a}\equiv0\pmod {p^3}
}
\tag{2.2}
\]
for 1 <= a < p and 0 <= t < m. In polynomial notation,
\[
\boxed{p_{mp}(X)\equiv p_m(X^p)\pmod {p^3}.}
\tag{2.3}
\]
Furthermore p^3 r_(mp) belongs to R and
\[
\boxed{p^3r_{mp}\equiv r_m\pmod {p^3}.}
\tag{2.4}
\]

### Proof: the scaled matrix is invertible over the local ring

Multiply every annihilation row of B_(mp) by p^3, leaving its
normalization row unchanged. Call the resulting matrix M. Write the
column and row indices as
\[
i=tp+a,\qquad j=sp+b,\qquad 0\le a,b<p.
\]
Every row residue b has s = 0,...,m-1. The column residue a = 0 has
t = 0,...,m; every other column residue has t = 0,...,m-1.

Since 1 <= a+b+1 <= 2p-1, the denominator i+j+1 is divisible by p
exactly when
\[
a+b+1=p.
\tag{2.5}
\]
For such an entry,
\[
\frac{p^3}{(i+j+1)^3}=\frac1{(t+s+1)^3}.
\tag{2.6}
\]
Here t+s+1 <= 2m < p, so this is in R. Every nonmatching entry is
p^3 times an element of R. Thus M is an R-matrix.

Group columns by a and rows by the complementary residue b = p-1-a.
Modulo p^3, the annihilation rows split into:

- one rectangular block A_m for a = 0;
- p-1 square blocks C_m, one for each a = 1,...,p-1;
- zero off-block entries.

Move the normalization row directly below the A_m rows. Its entries
are all one. The resulting block matrix is upper triangular in blocks:
its diagonal blocks are B_m and p-1 copies of C_m. The only possible
nonzero entries above these diagonal blocks come from the normalization
row. Therefore, modulo p and up to the signs of the row and column
permutations,
\[
\det M\equiv S_m\Delta_m^{p-1}.
\tag{2.7}
\]
The right side is a unit by (2.1). Hence det M is a unit of R, and
the adjugate formula proves that M is invertible over R.

The actual rational coefficient vector d_(mp) solves M d_(mp) = e_(mp).
Consequently d_(mp) is in R^(mp+1). This supplies local integrality
before any reduction of its coefficients modulo p^3.

Now put the smaller vector into the multiple-of-p columns:
\[
v_{tp}=d_{m,t},\qquad v_{tp+a}=0\quad(a\ne0).
\]
Equation (1.4) and the unit condition on S_m give d_m in R^(m+1).
The vector v has coefficient sum one. The displayed block description
and A_m d_m = 0 show
\[
Mv-e_{mp}\in(p^3R)^{mp+1}.
\]
Since M^(-1) has entries in R,
\[
d_{mp}-v=M^{-1}(e_{mp}-Mv)\in(p^3R)^{mp+1}.
\]
This proves (2.2) and (2.3).

### Proof: the harmonic readout

For 0 <= i <= mp, split the summation indices in H_i into multiples
and nonmultiples of p:
\[
p^3H_i
=H_{\lfloor i/p\rfloor}
+p^3\sum_{\substack{1\le a\le i\\p\nmid a}}a^{-3}.
\tag{2.8}
\]
Every term belongs to R, since floor(i/p) <= m < p, and therefore
\[
p^3H_i\equiv H_{\lfloor i/p\rfloor}\pmod {p^3}.
\]
Substitute this identity and (2.2) into the actual readout (1.2):
\[
p^3r_{mp}
\equiv\sum_{t=0}^m d_{m,t}H_t
=r_m\pmod {p^3}.
\]
This proves (2.4). ∎

### Exact finite exceptional set for a fixed order

Let num(q) mean the reduced integer numerator of a rational q. A
sufficient exceptional set, specified without any unknown quantity, is
\[
\mathcal E_m=
\{p\text{ prime}:p\le2m
\ \text{or}\ 
p\mid|\operatorname{num}(\Delta_m)\operatorname{num}(S_m)|\}.
\tag{2.9}
\]
For p > 2m, the denominators of both determinants are already prime to p.
Thus p outside this set is exactly enough for the unit conditions used
in the proof. The set is finite because both numerators are nonzero.
It is a sufficient set and is not asserted to be minimal.

For m = 1, Delta_1 = 1 and S_1 = 7/8, recovering the good-prime
congruence p^3 r_p congruent to 8/7 modulo p^3. The earlier more detailed
prime-order valuations are recorded in
[ZETA3_PRIME_LOCAL_ROOT_CONGRUENCES.md](ZETA3_PRIME_LOCAL_ROOT_CONGRUENCES.md).

## 3. Exact Richardson envelopes and a uniform dyadic contraction

Use the existing unmodified rational readout
\[
R_n=\frac{16r_{2n}-r_n}{15},\qquad
\varepsilon_n=\zeta(3)-R_n.
\tag{3.1}
\]
The refined enclosure gives, for every n >= 1,
\[
0<L(n)<\varepsilon_n<U(n)<\frac4{15n^5},
\tag{3.2}
\]
where
\[
L(x)=\frac{4x-1}
{15x(x+1)^2(x+2)(2x+1)^2},
\]
\[
U(x)=\frac{16x^2+31x+16}
{15x(x+1)^2(x+2)^2(2x+1)^2}.
\tag{3.3}
\]
These formulas follow by inserting the refined original-root endpoints
into (16 E_(2n)-E_n)/15. No asymptotic expansion is assumed.

### Lemma 3.1: contraction at all positive orders

For every real x >= 1,
\[
\frac{U(2x)}{L(x)}
=\frac{(32x^2+31x+8)(x+2)}
{4(4x-1)(4x+1)^2}
\le\frac{71}{100}.
\tag{3.4}
\]
All denominators are positive. After multiplying them out, the claimed
inequality is exactly
\[
\begin{aligned}
&71\,[4(4x-1)(4x+1)^2]
-100\,[(32x^2+31x+8)(x+2)]\\
&\qquad=(x-1)(14976x^2+10020x+1884)\ge0.
\end{aligned}
\tag{3.5}
\]
The strict error endpoints therefore imply
\[
\boxed{0<\varepsilon_{2n}<\frac{71}{100}\varepsilon_n
<\varepsilon_n\qquad(n\ge1).}
\tag{3.6}
\]
In particular R_(2n) > R_n. This is an all-order dyadic statement;
it asserts no consecutive-order monotonicity of the Richardson sequence.

## 4. Fixed anchors and the explicit three-order combination

Put
\[
A=R_1=\frac{514504}{431025}>0,\qquad B=R_2,\qquad D=B-A.
\tag{4.1}
\]
The value of A uses only the established actual values
r_1 = 8/7 and r_2 = 4887/4105.

By (3.6), D > 0. The exact endpoints at 1 and 2 give the more useful
quantitative estimate
\[
D=\varepsilon_1-\varepsilon_2
>L(1)-U(2)
=\frac1{540}-\frac{71}{54000}
=\frac{29}{54000}.
\tag{4.2}
\]
Also B < zeta(3). The original refined enclosure at order 2 gives
\[
\zeta(3)<\frac{4887}{4105}+\frac1{72}<\frac{29}{24},
\tag{4.3}
\]
because the last rational gap is 583/147780 > 0. Hence
\[
0<A<B<\frac{29}{24},\qquad
\frac{B}{D}<2250.
\tag{4.4}
\]

Define the anchored family at every natural order by
\[
\boxed{
T_n=\frac{B R_n-A R_{2n}}{D}.
}
\tag{4.5}
\]
This is completely specified by the original roots. In terms of the
three raw orders it is
\[
T_n=c_1r_n+c_2r_{2n}+c_4r_{4n},
\tag{4.6}
\]
where the fixed rational coefficients are
\[
\boxed{
c_1=-\frac{B}{15D},\qquad
c_2=\frac{16B+A}{15D},\qquad
c_4=-\frac{16A}{15D}.
}
\tag{4.7}
\]
They satisfy three exact identities:
\[
\boxed{
c_1+c_2+c_4=1,\qquad
c_1+\frac{c_2}{2^4}+\frac{c_4}{4^4}=0,\qquad
c_1r_1+c_2r_2+c_4r_4=0.
}
\tag{4.8}
\]
The first follows from B-A = D. The second follows by cancellation
of -B, B+A/16, and -A/16. For the third, its numerator is
\[
B(16r_2-r_1)-A(16r_4-r_2)=15BA-15AB=0.
\]
Thus T_1 = 0. The first identity preserves the target, the second
cancels the leading real quartic term, and the third cancels the
prime pole after applying Theorem 2.1. All three are proved identities
of the specified coefficients, not additional assumptions.

### Theorem 4.1: strict positive quintic error at every positive order

For every n >= 1,
\[
\boxed{
\frac1{540n^5}<\varepsilon_n<\zeta(3)-T_n<\frac{600}{n^5}.
}
\tag{4.9}
\]

Indeed,
\[
\zeta(3)-T_n
=\frac{B\varepsilon_n-A\varepsilon_{2n}}{D}
=\varepsilon_n+\frac{A}{D}
  (\varepsilon_n-\varepsilon_{2n})
>\varepsilon_n>0.
\tag{4.10}
\]
The strict inequality uses A/D > 0 and the proved contraction (3.6).
For the upper bound, subtracting A epsilon_(2n) decreases the numerator:
\[
\zeta(3)-T_n
<\frac{B}{D}\varepsilon_n
<2250\frac4{15n^5}
=\frac{600}{n^5}.
\tag{4.11}
\]
Finally, for n >= 1,
\[
4n-1\ge3n,\quad n+1\le2n,\quad n+2\le3n,\quad2n+1\le3n,
\]
so L(n) >= 1/(540 n^5). The strict lower endpoint in (3.2) gives
the first inequality in (4.9). ∎

The coefficient magnitudes are also bounded independently of n:
\[
|c_1|+|c_2|+|c_4|
=\frac{17(A+B)}{15D}<5100.
\tag{4.12}
\]
This bounds their magnitudes. Their exact common denominator is a
separate fixed integer, specified next.

## 5. A fixed integer formula and exact prime exceptions

Write the fixed positive rationals in lowest terms as
\[
A=a/d,\qquad B=b/e,\qquad a,b,d,e\in\mathbb Z_{>0}.
\]
Set
\[
M=bd,\qquad N=ae,\qquad C=15(M-N)>0.
\tag{5.1}
\]
All these are fixed, explicitly determined integers. Formula (4.6) is
equivalently
\[
\boxed{
T_n=\frac{-M r_n+(16M+N)r_{2n}-16N r_{4n}}{C}.
}
\tag{5.2}
\]
In particular the integer combination coefficients and C do not grow
with n. No lattice search or unspecified choice of coefficients is used.

Define the finite sufficient exceptional prime set
\[
\boxed{
\mathcal E=\left\{p\text{ prime}:
p\le8\ \text{or}\
p\mid C\prod_{m\in\{1,2,4\}}
|\operatorname{num}(\Delta_m)\operatorname{num}(S_m)|
\right\}.
}
\tag{5.3}
\]
The product is a nonzero, completely specified integer. The determinants
have orders only 1, 2, and 4. This definition is an exact finite set,
without requiring its factorization. It is not claimed to be minimal.

### Theorem 5.1: removal of the selected prime denominator

For every prime p outside E,
\[
\boxed{T_p\in\mathbb Z_{(p)},\quad\text{equivalently}\quad
p\nmid\operatorname{den}(T_p).}
\tag{5.4}
\]

Apply Theorem 2.1 at m = 1, 2, and 4. All c_m are in R, since their
common denominator C is a unit. Therefore
\[
p^3T_p
\equiv c_1r_1+c_2r_2+c_4r_4
=0\pmod {p^3}.
\]
Thus p^3 T_p lies in p^3 R, and cancellation in the rational field
gives T_p in R. This proves removal of the entire possible p^-3 pole,
not merely cancellation modulo p of a scaled numerator. ∎

## 6. The exact denominator gain and its boundary

Let q_n be the positive reduced denominator of the original r_n and put
\[
Q_n=\operatorname{lcm}(q_n,q_{2n},q_{4n}).
\]
From the explicit integer formula (5.2),
\[
\boxed{\operatorname{den}(T_n)\mid C Q_n\qquad(n\ge0).}
\tag{6.1}
\]
At a good prime p, the dilation theorem shows v_p(r_(mp)) >= -3 for
m = 1,2,4. For m = 1 the value r_1 = 8/7 is a p-unit, since p > 8,
so (2.4) gives v_p(r_p) = -3 exactly. Consequently
\[
v_p(Q_p)=3.
\tag{6.2}
\]
Since p is prime to C and to den(T_p), (6.1) improves to the exact
divisibility statement
\[
\boxed{\operatorname{den}(T_p)\mid\frac{C Q_p}{p^3}
\qquad(p\notin\mathcal E).}
\tag{6.3}
\]
The quotient on the right is an integer.

This is a genuine p^3 saving from the available three-order common
multiplier. It does not show that the full denominator has decreased
relative to the two-order Richardson denominator: the new common
multiplier includes q_(4p). No estimate here controls its other
prime factors or their possible cancellation.

The positive two-sided error (4.9) makes the remaining direct-form
criterion precise. Along any unbounded sequence of positive orders,
\[
\boxed{
\operatorname{den}(T_n)\,[\zeta(3)-T_n]\longrightarrow0
\quad\Longleftrightarrow\quad
\operatorname{den}(T_n)=o(n^5).
}
\tag{6.4}
\]
This equivalence follows immediately by multiplying (4.9) by the
denominator. It is restricted to direct small integer forms from this
specified T_n. The new local theorem does not prove its right side.

To see why prime integrality and positive quintic error alone cannot
close the argument, take any rational x = a/b and, at primes p not
dividing b, put
\[
t_p=x-\frac1{p^5+1}.
\]
Then t_p has denominator prime to p, lies strictly below the rational
target, and has error asymptotic to p^-5. This is a counterexample to
an inference from those output properties alone. It is not a model
of the complete cube moment equations.

## 7. A useful audit of unrestricted integer combinations

There is a separate elementary reason that unrestricted geometry-of-numbers
combinations of the original forms cannot supply nonvanishing automatically.
For a real variable x, the first three actual root forms are
\[
\ell_0=x,\qquad\ell_1=7x-8,\qquad
\ell_2=4105x-4887.
\]
They already generate every integer linear form in 1 and x:
\[
\boxed{
B x-A=(B-172A)\ell_0+611A\,\ell_1-A\,\ell_2
\qquad(A,B\in\mathbb Z).
}
\tag{7.1}
\]
The verification uses 611*7-4105 = 172 and 611*8-4887 = 1.
If |A|,|B| <= H, all three coefficients in (7.1) have magnitude at
most 611H.

Thus merely allowing several actual orders does not create an
irrationality mechanism: their integer module already is all of
Z*x + Z. If x is rational, that module contains a zero form, which a
generic approximation argument may select. The anchored family avoids
this particular nonvanishing gap through the proved strict error
(4.10), while retaining the separate full-height obligation (6.4).

## 8. Faithful next formalization boundary

The smallest useful next Lean module can construct the actual anchored
family (4.5) from the existing rational Richardson definition and prove:

- the exact factorization (3.5) and strict dyadic contraction (3.6);
- the actual anchor inequalities (4.2)--(4.4);
- the three fixed coefficient identities (4.8);
- the unconditional actual positive error bounds (4.9);
- the fixed common-denominator divisibility (6.1).

These are finite rational/real algebra using existing admitted interfaces.
They do not require a new irrationality hypothesis or local-ring API.

A separate generic congruence lemma may express that coefficients in
Z_(p), together with the three supplied scaled congruences, imply
p-integrality of their zero-anchor combination. Its hypotheses must
remain visible. Such a generic lemma is not a formalization of Theorem 2.1.

The substantive arithmetic edge still to formalize is the actual scaled
cube-matrix decomposition and its invertibility over Z_(p), including
the coefficient integrality before reduction. Only after that edge and
the actual anchored-family construction have matching native evidence
should a native bridge assert (5.4) or (6.3) for the actual roots.

No part of this note claims final certification, cofinal shifted-check
success, or an unconditional irrationality proof.
