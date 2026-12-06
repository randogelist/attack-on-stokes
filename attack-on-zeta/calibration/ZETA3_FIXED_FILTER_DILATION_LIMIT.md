# Fixed filters and the limits of cube-pole cancellation

Branch: main  
Target: B-Tier  
Date: 2026-12-06

## Status and result

This is a paper consequence of the actual cube-dilation theorem in
[ZETA3_CUBE_DILATION_ANCHORED_FAMILY.md](ZETA3_CUBE_DILATION_ANCHORED_FAMILY.md)
and the existing actual-root error bounds. It contains no new Lean
declaration, native-work claim, irrationality assumption, or root search.
The actual dilation theorem remains a paper theorem; a generic rational
cancellation edge does not formally establish it for the cube roots.

A fixed rational filter can remove the moving prime denominator pole in
a fixed cofactor class precisely when the corresponding seed is zero.
A normalized filter has only finitely many such seeds. For the specific
anchored three-order family, the only zero seed is order one.

## 1. Fixed filter and its explicit finite exceptions

Let S be a nonempty finite set of **positive** integers, let c_m be fixed
rational coefficients, and put

\[
F_n=\sum_{m\in S}c_m r_{mn},\qquad
\sum_{m\in S}c_m=1.
\tag{1.1}
\]

Here r_j is the unchanged reciprocal-cube determinant root. Positivity
of the multiplier indices matters: r_0=0, so allowing the filter c_0=1
would invalidate the normalized-limit conclusion below.

Write M=max S and choose a positive integer D with D c_m integral for
every m in S, for example the lcm of their reduced denominators. For
each positive integer a, let Delta_a and S_a denote the nonzero cube and
augmented normalization determinants defined in the dilation note.

For a fixed cofactor k >= 1, define the finite exceptional prime set

\[
\mathcal E_k=\left\{p\text{ prime}:
p\le2kM\ \text{or}\
p\mid D\prod_{m\in S}
|\operatorname{num}(\Delta_{mk})\operatorname{num}(S_{mk})|
\right\}.
\tag{1.2}
\]

Every integer in the product is nonzero. Thus this is a finite set
specified entirely by the fixed filter and its finitely many order-mk
matrices. It need not be factored, and is not asserted to be minimal.

For p outside E_k, all c_m belong to Z_(p), and the actual dilation
theorem applies to each fixed order mk. The same conditions also make
each r_(mk) locally integral: the normalization matrix at order mk has
entries in Z_(p) and unit determinant, its normalized coefficient vector
is in Z_(p), and all harmonic denominators have indices at most mk < p.
Consequently F_k belongs to Z_(p).

## 2. Exact denominator transfer from a fixed seed

### Theorem 2.1: local coset identity and exact prime part

Fix k >= 1. For every prime p outside E_k,

\[
\boxed{F_{kp}-\frac{F_k}{p^3}\in\mathbb Z_{(p)}.}
\tag{2.1}
\]

If u_k is the reduced integer numerator of F_k, then the exact p-part
of the positive reduced denominator is

\[
\boxed{
p^{v_p(\operatorname{den}(F_{kp}))}
=\frac{p^3}{\gcd(p^3,|u_k|)}.
}
\tag{2.2}
\]

The formula includes F_k=0, using gcd(p^3,0)=p^3.

**Proof.** Dilation at each order mk gives

\[
p^3r_{mkp}-r_{mk}\in p^3\mathbb Z_{(p)}.
\]

Multiply by the locally integral c_m, sum, and divide by p^3 to obtain
(2.1). Write F_k=u_k/v_k in lowest terms, with p not dividing v_k,
and write the local residual in (2.1) as a/b, with p not dividing b.
Then

\[
F_{kp}=\frac{b u_k+v_kp^3a}{b v_kp^3}.
\tag{2.3}
\]

If p^e exactly divides u_k with e < 3, the numerator in (2.3) has
exactly that valuation: its first summand has valuation e and its
second has valuation at least three. Reduction leaves denominator
valuation 3-e. If p^3 divides u_k, including u_k=0, F_k/p^3 and the
residual in (2.1) are locally integral, so F_(kp) has denominator
valuation zero.
These cases are precisely (2.2). No p-adic limit is involved. QED.

### Corollary 2.2: cancellation is equivalent to a zero seed

For each fixed positive k, the following are equivalent:

1. F_k=0.
2. F_(kp) is p-integral for all but finitely many primes p.
3. F_(kp) is p-integral for infinitely many primes p.

If F_k is nonzero, the complementary conclusion is exact:

\[
\boxed{v_p(\operatorname{den}(F_{kp}))=3}
\tag{2.4}
\]

for every prime outside E_k and the finite prime support of u_k.

Indeed, (2.2) says that cancellation at a good prime occurs exactly
when p^3 divides u_k. A nonzero integer has only finitely many prime
divisors; a zero seed cancels at every good prime. Euclid's infinitude
of primes supplies infinitely many good primes after finite exclusions.

The local identity (2.1) itself does not require the normalization
sum c_m=1. Normalization is used in the next section.

## 3. Only finitely many cofactor classes can cancel

The accepted original-root enclosure gives, for every j >= 1,

\[
0<E_j:=\zeta(3)-r_j<j^{-4}.
\tag{3.1}
\]

See
[Zeta3RefinedEnclosureBridge.lean](../OddZetaConditional/Zeta3RefinedEnclosureBridge.lean).
Define the positive rational constant

\[
C_4=\sum_{m\in S}\frac{|c_m|}{m^4}>0.
\tag{3.2}
\]

The coefficient sum in (1.1) gives the quantitative convergence

\[
\boxed{|F_k-\zeta(3)|
\le\sum_{m\in S}|c_m|E_{mk}<\frac{C_4}{k^4}.}
\tag{3.3}
\]

The last inequality is strict because at least one coefficient is
nonzero. Therefore a zero seed must satisfy

\[
\boxed{k^4<\frac{C_4}{\zeta(3)}<C_4,}
\tag{3.4}
\]

where zeta(3)>1 follows directly from its positive defining series.
In particular F_k is positive whenever k^4 >= C_4.

Combining (3.4) with Corollary 2.2 proves the global fixed-filter
obstruction:

> A fixed normalized rational filter supported on positive orders can
> cancel the moving prime pole on infinitely many primes in only
> finitely many fixed cofactor classes k. It cannot do so in infinitely
> many distinct cofactor classes.

If the coefficients are nonnegative, C_4 <= 1, so there are no zero
seeds at any positive order. A filter that cancels even one such class
must use a negative coefficient.

## 4. The anchored filter cancels exactly the seed k=1

Retain the actual Richardson and anchored definitions from the dilation
note:

\[
R_n=\frac{16r_{2n}-r_n}{15},\qquad
A=R_1=\frac{514504}{431025},\quad B=R_2,\quad D=B-A,
\]
\[
T_n=\frac{B R_n-A R_{2n}}D.
\tag{4.1}
\]

The three raw-order coefficients on {1,2,4} sum to one, and T_1=0
exactly. We now show T_n>0 for every n >= 2 without evaluating any new
root or searching any seed.

The existing bounds give 0<A<B<29/24 and, with
epsilon_n=zeta(3)-R_n,

\[
0<\epsilon_n<U(n),\qquad
U(x)=\frac{16x^2+31x+16}
{15x(x+1)^2(x+2)^2(2x+1)^2}.
\tag{4.2}
\]

For every real x >= 2,

\[
\frac{x}{(x+1)^2}\le\frac29,
\]

because the cleared inequality is (2x-1)(x-2)>=0. Consequently

\[
\begin{aligned}
U(x)
&=\frac{16x/(x+1)^2+31/(x+1)^2+16/[x(x+1)^2]}
 {15(x+2)^2(2x+1)^2}\\
&\le\frac{32/9+31/9+8/9}{15\cdot16\cdot25}
=\frac{71}{54000}=U(2).
\end{aligned}
\tag{4.3}
\]

The accepted original error lower bound at order two gives
zeta(3)>4887/4105+1/144. Hence

\[
D=\zeta(3)-\epsilon_2-A
>\delta_0:=\frac{4887}{4105}+\frac1{144}
-\frac{514504}{431025}-\frac{71}{54000}
=\frac{47588}{19396125}.
\tag{4.4}
\]

The needed rational comparison is explicit:

\[
\delta_0-\frac{29}{24}\frac{71}{54000}
=\frac{6440719}{7448112000}>0.
\tag{4.5}
\]

Since A, D and epsilon_(2n) are positive, for n >= 2 we have

\[
\begin{aligned}
\zeta(3)-T_n
&=\frac{B\epsilon_n-A\epsilon_{2n}}D
<\frac BD U(n)\\
&\le\frac BD\frac{71}{54000}
<\frac{11833073}{18273792}<1.
\end{aligned}
\tag{4.6}
\]

Thus T_n>zeta(3)-1>0 for every n >= 2. Together with T_1=0 this proves

\[
\boxed{T_k=0\quad\Longleftrightarrow\quad k=1
\qquad(k\ge1).}
\tag{4.7}
\]

By Corollary 2.2, the anchored family is p-integral at T_p for every
good prime, but for **each fixed k >= 2**,

\[
\boxed{v_p(\operatorname{den}(T_{kp}))=3}
\tag{4.8}
\]

at all but finitely many primes. Its prime-pole cancellation does not
propagate to any other fixed cofactor class.

## 5. What the theorem does and does not settle

All statements fix the filter first and then fix k before varying p.
The exceptional set depends on k. The proof gives no uniform control
when k grows with p, and it does not apply to a filter whose coefficients
or support change with n. A finite list of fixed cofactor classes can
share the union of their finite exceptional sets; an infinite list
cannot be treated that way without a new estimate.

Even for a nonzero seed, (2.4) supplies only a cubic lower bound along
n=kp: den(F_n)>=p^3=(n/k)^3. It does not exclude a subquintic reduced
denominator for a quintic-error family. Nor may the fixed-k statements
be multiplied over prime divisors of a general n without controlling
the varying cofactor exceptions.

For the anchored family, the selected prime saving at n=p remains
valid. The result above identifies its exact fixed-filter limitation;
it neither bounds the other cofactor primes nor closes the remaining
irrationality argument.
