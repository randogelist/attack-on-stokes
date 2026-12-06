# Richardson denominators: exact cancellation and the remaining arithmetic obstruction

Branch: main  
Target: B-Tier  
Date: 2026-12-06

## Status and scope

This note proves finite denominator identities and an all-order obstruction
for a specified unreduced clearing of the actual Richardson readout. It also
records a small read-only analysis of the existing exact root archive.

The rational readout is the unchanged

\[
R_n=\frac{16r_{2n}-r_n}{15},\qquad
r_n=\operatorname{determinantRoot}(3,n).
\]

The refined Richardson source supplies positive errors of order n^(-5).
No assertion in this note proves a global growth bound for the **reduced**
denominator of R_n, or proves or refutes subquintic growth along an unbounded
subsequence. The finite observations are exact Python integer arithmetic,
not new Lean certificates. No local Lean, Lake, kernel audit, native-worker
or CI state request, hashing, or remote mutation was performed for this note.

## 1. Exact reduction of two rational inputs

Let

\[
a=\frac uv,\qquad b=\frac wz,
\qquad v,z>0,\qquad
\gcd(|u|,v)=\gcd(|w|,z)=1.
\]

Define

\[
g=\gcd(v,z),\qquad v_0=v/g,\qquad z_0=z/g,
\qquad L=\operatorname{lcm}(v,z)=gv_0z_0,
\]
\[
N=16wv_0-uz_0,\qquad h=\gcd(16,z_0),\qquad F=v_0z_0/h.
\]

Then

\[
\frac{16b-a}{15}=\frac{N}{15L}.
\]

### Theorem 1: the only possible cancellation outside the common denominator

\[
\boxed{\gcd(|N|,v_0z_0)=h.}
\tag{1.1}
\]

**Proof.** The integers v_0 and z_0 are coprime. Modulo v_0,
N is congruent to -u z_0. Both u and z_0 are coprime to v_0, so
gcd(|N|,v_0)=1. Modulo z_0, N is congruent to 16w v_0. Since
w v_0 is coprime to z_0,

\[
\gcd(|N|,z_0)=\gcd(16,z_0)=h.
\]

Coprimality of v_0 and z_0 proves (1.1). In particular h divides N. ∎

Consequently N/h and F are coprime. Cancelling h first and then reducing
the remaining fraction gives the exact positive denominator q:

\[
\boxed{
q=\operatorname{den}\left(\frac{16b-a}{15}\right)
=F\,\frac{15g}{\gcd(|N|/h,15g)}.
}
\tag{1.2}
\]

Indeed, after the first cancellation the numerator is N/h and the
denominator is 15gF. Since gcd(|N|/h,F)=1, every remaining common factor
is contained in 15g. Equivalently,

\[
\gcd(|N|,15L)=h\gcd(|N|/h,15g).
\tag{1.3}
\]

These formulas also cover N=0: in that case (1.1) forces F=1, and
(1.2) yields q=1.

In particular,

\[
\boxed{\frac{v_0z_0}{\gcd(16,z_0)}\mid q,\qquad
q\mid15\operatorname{lcm}(v,z).}
\tag{1.4}
\]

The lower divisibility statement identifies factors that no numerator
cancellation can remove. The upper statement alone does not establish a
small denominator.

## 2. A stronger prime-by-prime survival theorem

For a prime p, write alpha=v_p(v) and beta=v_p(z).

### Theorem 2: unequal odd-prime denominator valuations survive in full

If p is odd and alpha is different from beta, then

\[
\boxed{
v_p\!\left(\operatorname{den}\frac{16b-a}{15}\right)
=\max(\alpha,\beta)+v_p(15).
}
\tag{2.1}
\]

**Proof.** A difference between alpha and beta means p divides
v_0z_0. Since p is odd, it does not divide h, which divides 16.
Equation (1.1) therefore says p does not divide N. The denominator
15L has valuation max(alpha,beta)+v_p(15), and none of it cancels. ∎

Thus cancellation of an odd prime already present in a source denominator
requires the two original denominators to have **equal** positive
valuations at that prime. Mere occurrence of the prime in both denominators
is insufficient. Division by 15 adds one denominator exponent at p=3 or
p=5 whenever the valuations are unequal. If both original valuations are
zero, cancellation of the newly introduced factor 3 or 5 is a separate
possibility and is covered by (1.2).

Define the finite odd-prime product

\[
U(v,z)=
\prod_{\substack{p\ \mathrm{odd\ prime}\\v_p(v)\ne v_p(z)}}
p^{\max(v_p(v),v_p(z))}.
\]

Theorem 2 immediately gives

\[
\boxed{U(v,z)\mid q.}
\tag{2.2}
\]

The prime 2 is deliberately omitted. Multiplication of b by 16 reduces
its denominator's 2-adic valuation from beta to max(beta-4,0). After
that adjustment, unequal denominator valuations again force the larger
one to survive. No such adjustment is needed at an odd prime.

## 3. Specialization to the actual determinant roots

Write the actual reduced roots as

\[
r_n=u_n/v_n,\qquad r_{2n}=u_{2n}/v_{2n}.
\]

Apply (1.2) and (2.2) with

\[
v=v_n,\quad z=v_{2n},\quad u=u_n,\quad w=u_{2n}.
\]

These are unconditional finite formulas for the actual Richardson
denominator q_n^R=den(R_n). In particular,

\[
\boxed{U(v_n,v_{2n})\le q_n^R.}
\tag{3.1}
\]

Hence a subsequence with q_n^R=o(n^5) would necessarily have
U(v_n,v_{2n})=o(n^5). That is only a necessary consequence of the exact
divisibility theorem; no such subsequence has been constructed. Small U
would not be sufficient, because the matched-valuation factors in (1.2)
can survive as well.

The current real determinant and Christoffel estimates do not bound this
prime-valuation mismatch product. The existing prime-local cube identities
also do not give an all-order lower growth bound for it. In particular,
a fixed-m dilation identity at orders mp controls a specified prime p;
it does not control the remaining prime factors of the large determinant
cofactors.

## 4. A compact exact check of the existing archive

Only the seven pairs n,2n listed below were inspected. Both roots in each
pair were already present in the existing archive through order 80; no
root or annihilator was recomputed. The archive was generated by
[the exact determinant probe](tools/zeta3_determinant_probe.py).

Every entry labelled "digits" is the number of decimal digits of the
indicated positive integer. The final column is the **exact** cancellation
factor gcd(|N|,15L), not its digit count.

| n | digits(v_n) | digits(v_(2n)) | digits(gcd) | digits(lcm) | digits(U) forced by Theorem 2 | digits(den(R_n)) | exact cancellation from 15*lcm |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 4 | 1 | 5 | 5 | 6 | 1 |
| 2 | 4 | 19 | 1 | 22 | 21 | 23 | 8 |
| 3 | 11 | 41 | 1 | 51 | 50 | 51 | 8 |
| 5 | 31 | 114 | 6 | 139 | 137 | 139 | 8 |
| 10 | 114 | 473 | 6 | 581 | 579 | 582 | 8 |
| 20 | 473 | 1919 | 21 | 2372 | 2354 | 2372 | 8 |
| 40 | 1919 | 7631 | 45 | 9506 | 9469 | 9505 | 40 |

For these selected orders, almost all observed denominator height is in
prime powers that the subtraction cannot cancel. For example, the
unequal-valuation odd-prime factors alone force 9469 decimal digits at
order 40, while the actual reduced Richardson denominator has 9505.

This is finite evidence. It does not exclude exceptional orders outside
the inspected set or prove any asymptotic law for U or q_n^R.

### Computing the forced product without factoring large integers

The primes occurring to unequal valuations are precisely the primes
dividing v_0z_0. Remove its factors of 2 to obtain the odd integer seed.
Starting from gcd(L,seed), repeatedly absorb common factors with the
remaining quotient of L:

```python
def odd_unequal_survivor(v, z):
    g = gcd(v, z)
    seed = (v // g) * (z // g)
    while seed % 2 == 0:
        seed //= 2
    L = v * (z // g)
    U = gcd(L, seed)
    remainder = L // U
    while True:
        common = gcd(U, remainder)
        if common == 1:
            return U
        U *= common
        remainder //= common
```

The support of U never changes after initialization. Each nonterminal
step decreases the positive remainder, and at termination no copy of a
prime already in U remains outside it. Thus the output is exactly the
product U(v,z), with the full valuations inherited from L. This algorithm
requires only integer gcd and exact division, not factorization.

The archive analysis checked both the exact denominator formula (1.2)
and divisibility by this forced product. It used no numerical zeta value
or irrationality premise.

## 5. A global obstruction for the direct unreduced product clearing

There is a separate all-order negative result for a concrete clearing
operation. It must not be confused with a lower bound for the fully
reduced denominator.

Choose integer reciprocal-cube annihilators at orders n and 2n whose
coefficient sums S_n and S_(2n) are positive. Such a choice can be made
primitive, but primitivity is not needed below. Their harmonic readouts
have denominators dividing ell_n^3 and ell_(2n)^3, respectively, where
ell_k=lcm(1,...,k). Therefore

\[
C_n=15\ell_{2n}^3 S_nS_{2n}
\]

is a positive integer and C_n R_n is an integer.

The exact positive Richardson error endpoint is

\[
\zeta(3)-R_n>
\frac{4n-1}{15n(n+1)^2(n+2)(2n+1)^2}.
\]

Since S_n S_(2n)>=1, it follows that

\[
C_n(\zeta(3)-R_n)>
\ell_{2n}^3\,
\frac{4n-1}{n(n+1)^2(n+2)(2n+1)^2}.
\tag{5.1}
\]

For n>=2, the three consecutive integers 2n,2n-1,2n-2 give

\[
\ell_{2n}\ge\operatorname{lcm}(2n,2n-1,2n-2)
=n(2n-1)(2n-2)\ge\frac32n^3.
\]

Also, for n>=2,

\[
4n-1\ge\frac72n,\qquad
n+1\le\frac32n,\qquad n+2\le2n,\qquad2n+1\le\frac52n.
\]

Consequently,

\[
\frac{4n-1}{n(n+1)^2(n+2)(2n+1)^2}
\ge\frac{28}{225}\,n^{-5}.
\]

Substituting in (5.1) proves the complete all-order bound

\[
\boxed{
C_n(\zeta(3)-R_n)>\frac{21}{50}n^4\longrightarrow\infty
\qquad(n\ge2).
}
\tag{5.2}
\]

Thus this natural product clearing cannot yield small positive integer
forms, even though its unscaled rational approximation error is quintic.
A reduced-denominator argument must remove substantial common factors
from this representation. Equations (1.2) and (2.1) identify exactly
which cancellation is possible when one starts instead from the two
already reduced roots.

## 6. Exact remaining arithmetic problem

The conclusions are narrower than a global impossibility theorem:

- The direct unreduced product clearing is ruled out by (5.2).
- Unequal odd-prime denominator valuations cannot cancel, by (2.1).
- The selected archived orders show large forced surviving factors.
- No all-order lower bound for U(v_n,v_(2n)) has been established.
- No unbounded subsequence with den(R_n)=o(n^5) has been constructed.

A proof of a global reduced-denominator obstruction would require an
actual cube-family theorem controlling the mismatched cofactor prime
factors, or another lower bound of comparable strength. Conversely, an
argument for small Richardson forms must demonstrate cancellation in the
actual reduced data; positivity, faster real convergence, and the upper
divisibility by 15*lcm do not supply it.

The formal scalar and denominator APIs used by the existing bridge are
in [Zeta3RefinedRichardsonBridge.lean](../OddZetaConditional/Zeta3RefinedRichardsonBridge.lean).
The basic rational upper-divisibility lemmas are the pinned Mathlib
`Rat.sub_den_dvd_lcm` and `Rat.mul_den_dvd`, in
[Data/Rat/Lemmas.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Data/Rat/Lemmas.lean).
The stronger exact reduction, prime-survival statements, and lower bound
in this note are paper proofs; this note adds no Lean theorem or native
acceptance claim.
