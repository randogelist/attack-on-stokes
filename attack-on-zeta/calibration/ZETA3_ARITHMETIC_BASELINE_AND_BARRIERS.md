# Actual zeta-three roots: exact baseline, arithmetic barriers, finite witnesses

Branch: main  
Target: B-Tier research  
Date: 2026-12-06

This note uses the existing roots `determinantRoot 3 n`. It gives an exact
identification with a published sequence, proves arithmetic barriers and
divisibility statements on paper, and records bounded exact Python
evidence. It does not prove arithmetic cofinality or use a known
irrationality theorem as a premise.

## Evidence and source context

The recorded native WorkChecks on assigned workers E3 and E4 both finished
with exit status 0 for the exact target
`+OddZetaConditional.Zeta3AnalyticWorkCheck:leanArts` at source commit
`546af6e9f3321f79d996a0de4e71e41eded00e26`. That target built the imported
integration module `OddZetaConditional.Zeta3BetaAdmission` and its proof
chain. This supplies matching native work-check evidence for the all-order
strict actual-root enclosure. The final irrationality receiver still takes
the explicit arithmetic hypothesis
`Zeta3DualCertificate.CofinalShiftedCertificate`, denoted G below.

| Material | Evidence represented here | Limitation |
|---|---|---|
| Actual-root strict enclosure and analytic integration | Dual native WorkCheck exit 0 at the exact source above | Work-check acceptance is not final certification or database admission |
| Pascal identification and arithmetic results in this note | Complete paper arguments | They are not represented as newly checked Lean theorems |
| Finite shifted-check witnesses and primitive-gcd samples | Exact integer/rational Python calculations | Bounded evidence; the large-root witnesses have not been admitted as Lean theorems |
| Cofinal shifted-certificate hypothesis G | Explicit remaining mathematical obligation | No proof or unconditional irrationality conclusion is supplied |

This note was prepared after the recorded source. Its new text is not
covered merely by the earlier source's pass. No local Lean, Lake, or kernel
process was run in preparing it, and no final certification is claimed.

## 1. Exact identification with Ferguson's Hankel approximants

For an integer w >= 2, put

\[
H_j^{(w)}=\sum_{r=1}^j r^{-w},\qquad
M_n(X)=(X-H_{i+j}^{(w)})_{0\le i,j\le n},\qquad
\Delta_n(X)=\det M_n(X).
\]

Define the lower triangular signed Pascal matrix

\[
T_{ia}=(-1)^a\binom ia\quad(0\le a\le i\le n),
\]

with zero entries for a>i. Its i-th row is the coefficient vector of
(1-t)^i, and its determinant is (-1)^(n(n+1)/2). Consequently
det(T)^2=1.

Vandermonde convolution gives the following identity of matrices over
Q[X]:

\[
(TM_n(X)T^{\mathsf T})_{ij}
=\sum_{\ell=0}^{i+j}(-1)^\ell\binom{i+j}{\ell}
  (X-H_\ell^{(w)}).
\]

For i=j=0 the entry is X. For m=i+j>=1, the coefficient of X vanishes.
Interchanging the two finite sums in the harmonic term gives

\[
\begin{aligned}
-\sum_{\ell=0}^m(-1)^\ell\binom m\ell H_\ell^{(w)}
&=-\sum_{r=1}^m r^{-w}
     \sum_{\ell=r}^m(-1)^\ell\binom m\ell\\
&=\sum_{r=1}^m\frac{(-1)^{r-1}\binom{m-1}{r-1}}{r^w}
 =:a_m.
\end{aligned}
\]

The second equality uses the finite alternating-binomial tail identity
sum_(ell=r)^m (-1)^ell choose(m,ell)=(-1)^r choose(m-1,r-1), obtained
directly from Pascal's identity by cancellation.

Therefore T M_n(X) T^T is exactly the Hankel matrix with a_0=X and the
rational entries a_m above for m>=1. Timothy Ferguson's 2020 paper
[Rational Approximations via Hankel Determinants][Ferguson] defines

\[
P_j=-\det(a_{i+\ell})_{0\le i,\ell\le j+1}\quad(a_0=0),
\qquad
Q_j=\det(a_{i+\ell+2})_{0\le i,\ell\le j}.
\]

Expanding the transformed determinant in its sole X-dependent entry yields

\[
\boxed{\Delta_n(X)=Q_{n-1}X-P_{n-1},\qquad
 r_n=\frac{P_{n-1}}{Q_{n-1}}\quad(n\ge1).}
\]

This is equality of the sequences, not an analogy or an asymptotic
comparison. It holds for w=3 and w=5, and more generally every w>=2.
The case n=0 is separately Delta_0(X)=X and r_0=0.

Ferguson's Theorem 1 and zeta example supply the definitions and moments
used above; his Table 2 gives the same initial zeta-three values 8/7 and
4887/4105. His abstract explicitly limits the arithmetic strength of
these approximants. The full Pascal-transform derivation here supplies
the connection to the current harmonic-moment definitions.

The sequence remains different from Apéry's binomial recurrence
construction; the exact published baseline for these particular roots is
Ferguson's sequence. Apéry's original construction is described in his
[1979 paper][Apery]. Neither its irrationality conclusion nor any later
irrationality theorem is used here.

There is an earlier baseline for the coefficient polynomials themselves:
[Gill and Chien (2003)][Gill] use orthogonal polynomials for log^2(t) on
[0,1]. Their publisher's reference 15 lists 1, 8t-1, and
7992t^2-4104t+217, exactly the first integer reciprocal-cube annihilators.
Multiplying the weight by 1/2 leaves these orthogonality equations unchanged.

## 2. A universal obstruction to standard LCM clearing

Here w=3. Use the actual established strict lower bound

\[
\delta_n:=\zeta(3)-r_n>
\frac1{(n+1)^2(n+2)^2}\qquad(n\ge1).
\]

Let c_0,...,c_n be ANY nonzero integer reciprocal-cube annihilator:

\[
\sum_{i=0}^n\frac{c_i}{(i+j+1)^3}=0
\quad(0\le j<n).
\]

Its coefficient sum S is nonzero by the existing finite algebra. Change
the overall sign if necessary so that S>0, hence S>=1. The same algebra
identifies its readout as

\[
r_n=\frac{\sum_i c_i H_i^{(3)}}S.
\]

Let L_n=lcm(1,...,n). Since L_n^3 H_i^(3) is integral for every i<=n,

\[
J_n:=L_n^3\left(S\zeta(3)-\sum_i c_iH_i^{(3)}\right)
\in\mathbb Z\zeta(3)+\mathbb Z.
\]

But its size satisfies

\[
J_n=L_n^3S\delta_n>
\frac{L_n^3}{(n+1)^2(n+2)^2}.
\]

For n>=4, consecutive integers give an entirely elementary estimate.
The middle integer is coprime to both neighbours, and
gcd(n,n-2)=gcd(n,2)<=2. Thus

\[
\begin{aligned}
L_n&\ge\operatorname{lcm}(n,n-1,n-2)
=\frac{n(n-1)(n-2)}{\gcd(n,2)}\\
&\ge\frac{n(n-1)(n-2)}2
\ge\frac{3n^3}{16}.
\end{aligned}
\]

The last step uses n-1>=3n/4 and n-2>=n/2. Similarly,
n+1<=5n/4 and n+2<=3n/2, so

\[
(n+1)^2(n+2)^2\le\frac{225n^4}{64}.
\]

Consequently,

\[
\boxed{J_n>\frac{3}{1600}n^5\longrightarrow\infty
\qquad(n\ge4).}
\]

At n=4 the displayed lower bound is 48/25>1, and it increases thereafter.
This strengthens the coarser bound n^5/8192.

This applies to every integer scaling of the actual annihilator, including
a primitive integer vector. Standard LCM clearing therefore cannot produce
the small positive integer required by a direct irrationality argument.
If zeta(3) were rational, multiplying J_n by its fixed denominator would
still produce a growing integer, with no contradiction.

This obstruction is specific to the stated clearing operation. It does
not rule out a separately proved common-divisor cancellation, a different
linear form, or the full shifted-residue mechanism. Such an additional
arithmetic property would have to be established, rather than inferred
from positivity or the error bound.

## 3. Primitive cancellation and the direct unshifted small-form criterion

### 3.1 Exact separation of artificial clearing and genuine cancellation

Choose the integer annihilator c=(c_0,...,c_n) primitive, with coefficient
sum S_n>0. Write its harmonic readout in lowest terms:

\[
\sum_{i=0}^n c_iH_i^{(3)}=\frac{b_n}{t_n},
\qquad t_n>0,\quad\gcd(|b_n|,t_n)=1.
\]

Because L_n^3 clears every harmonic term, t_n divides L_n^3. Put

\[
A_n=\frac{L_n^3}{t_n}b_n,\qquad
B_n=L_n^3S_n,\qquad
g_n=\gcd(|b_n|,S_n).
\]

Here A_n and B_n are integers, B_n>0, and J_n=B_n*zeta(3)-A_n is the
form from section 2. Since gcd(|b_n|,t_n)=1,

\[
\gcd(|A_n|,B_n)
=\frac{L_n^3}{t_n}\gcd(|b_n|,t_nS_n)
=\frac{L_n^3}{t_n}g_n.
\]

It follows that the reduced numerator and positive denominator of the
unchanged root are exactly

\[
\boxed{r_n=\frac{u_n}{v_n},\qquad
u_n=\frac{b_n}{g_n},\qquad
v_n=\frac{t_nS_n}{g_n}.}
\]

Thus removing the artificial LCM factor does not remove the coefficient
sum. A further reduction requires a common divisor of the primitive
coefficient sum S_n and the harmonic numerator b_n. This formula is valid
for any integer scaling; primitive normalization removes the irrelevant
common scaling of the coefficients.

### 3.2 Scope: direct unshifted forms only

The actual strict enclosure is

\[
\frac1{(n+1)^2(n+2)^2}<\delta_n<
\frac1{n^2(n+1)^2}.
\]

Multiplying by n^4 and taking limits gives

\[
n^4\delta_n\longrightarrow1.
\]

Every positive integer multiplier M_n for which M_n*r_n is an integer
is a multiple of the reduced denominator v_n. Along any subsequence
n_j tending to infinity,

\[
v_{n_j}\delta_{n_j}\longrightarrow0
\quad\Longleftrightarrow\quad
\frac{v_{n_j}}{n_j^4}\longrightarrow0.
\]

Consequently, there exist arbitrarily small positive integer linear forms
M_n*zeta(3)-M_n*r_n along unbounded orders, using these exact unshifted
roots, if and only if

\[
\boxed{\liminf_{n\to\infty}\frac{v_n}{n^4}=0.}
\]

For the forward implication, v_n<=M_n and delta_n>0 let us replace the
multiplier by its minimum v_n. For the reverse implication, choose
M_n=v_n along a subsequence realizing the limit inferior. If zeta(3)
were a/d, each d*(v_n*zeta(3)-u_n) would then be a positive integer
tending to zero. This explains the criterion's use in a direct
irrationality argument; it does not establish the criterion for this
sequence.

Equivalently, the needed subsequence would satisfy

\[
\frac{t_nS_n}{g_nn^4}\longrightarrow0.
\]

In particular t_n/n^4 must tend to zero along that subsequence, because
g_n<=S_n and hence v_n>=t_n. The exact finite threshold is also useful:
for a fixed positive integer d, the inequality d*v_n*delta_n<1 requires

\[
dv_n<(n+1)^2(n+2)^2,
\]

and is guaranteed by

\[
dv_n\le n^2(n+1)^2.
\]

Strictness of both analytic endpoints accounts for these boundary choices.

**This criterion is expressly restricted to direct unshifted small
linear forms.** It is not a necessary condition for a passing shifted
factorial-residue certificate. Those checks can pass with very large
v_n, as the finite witnesses in section 8 demonstrate. It is also not a
claim that every possible irrationality proof must have subquartic
denominators.

### 3.3 Bounded primitive-gcd observations

Separate exact Fraction calculations solved the normalized annihilation
system for n=1,...,10, cleared the coefficient denominators, and divided
out their common gcd. Writing the harmonic readout as b_n/t_n then gave

\[
g_n=\gcd(|b_n|,S_n)=1
\]

at all ten tested orders. Thus v_n=t_nS_n in this finite sample.

| n | Decimal digits of S_n | t_n | Decimal digits of v_n |
|---:|---:|---:|---:|
| 1 | 1 | 1 | 1 |
| 2 | 4 | 1 | 4 |
| 3 | 9 | 27 | 11 |
| 4 | 16 | 216 | 19 |
| 5 | 26 | 27000 | 31 |
| 6 | 38 | 1000 | 41 |
| 7 | 53 | 68600 | 57 |
| 8 | 68 | 2744000 | 74 |
| 9 | 85 | 2000376000 | 94 |
| 10 | 105 | 2000376000 | 114 |

For example, the primitive coefficient sums at orders 1, 2, and 3 are
7, 4105, and 411204067. At order 3 the harmonic readout has denominator
27, giving v_3=27*411204067=11102509809.

These observations prove neither all-order coprimality nor a denominator
growth theorem. No sufficient asymptotic cancellation property has been
found.

## 4. Forced prime powers in the leading coefficient

There is an additional all-order divisibility constraint on every integer
reciprocal-cube annihilator. For n>=1,

\[
\boxed{\left(\frac{L_{2n}}{L_n}\right)^3\mid c_n.}
\]

Here c_n denotes its coefficient of t^n, not the normalized rational
coefficient.

**Proof.** The integer L_{2n}/L_n is squarefree: when the interval bound
doubles, the largest exponent of any prime in the LCM can increase by at
most one. Take a prime ell dividing this quotient. There is a power
q=ell^a satisfying n<q<=2n. Set j=q-n-1, so 0<=j<n. The corresponding
annihilation row is

\[
\sum_{i=0}^n\frac{c_i}{(i+q-n)^3}=0.
\]

Let M=lcm(q-n,q-n+1,...,q). The term i=n has denominator q^3.
Because all other denominators are positive and smaller than q=ell^a,

\[
v_\ell(M)=a,\qquad
\ell\nmid M/q,\qquad
\ell\mid M/(i+q-n)\quad(i<n).
\]

Multiplying the row by M^3 produces an integer equation. Every term with
i<n is divisible by ell^3; hence

\[
c_n(M/q)^3\equiv0\pmod{\ell^3}.
\]

The multiplier (M/q)^3 is invertible modulo ell^3, so ell^3 divides c_n.
Combining this for the distinct primes in the squarefree quotient
L_{2n}/L_n proves the claim.

This constrains integer coefficient clearing. It does not give a lower
bound for v_n or a bound on gcd(|b_n|,S_n), and must not be used as if it
settled reduced-denominator growth or residue cofinality.

## 5. What shifting the rational endpoint can cancel

Let r=u/v be in lowest terms, v>0, and let S be a positive integer.
Write the shifted lower endpoint in lowest terms as

\[
r+\frac1S=\frac{a}{w},\qquad w>0.
\]

Then

\[
\boxed{\frac{v}{\gcd(v,S)}\mid w,\qquad
w\ge\frac{v}{\gcd(v,S)}\ge\frac vS.}
\]

Indeed, S*w*r=S*a-w is an integer, so v divides S*w. Dividing by
gcd(v,S) gives the displayed divisibility, since the remaining parts of
v and S are coprime.

More precisely, if a prime ell divides v but does not divide S, then
the numerator u*S+v is an ell-unit, because u and v are coprime.
The denominator v*S therefore retains exactly the same ell-adic
valuation after reduction. Every prime power of v whose prime is
outside S survives the shift.

For the determinant certificate, take S=(n+1)^2(n+2)^2. Fraction
cancellation alone can then remove at most a quartic factor from v_n.
The interval above the shifted lower endpoint has width

\[
W_n=\frac1{n^2(n+1)^2}-\frac1{(n+1)^2(n+2)^2}
=\frac4{n^2(n+1)(n+2)^2}.
\]

The bound on w_n is not a no-go theorem for the shifted certificate.
In particular, this argument does not provide a matching lower bound
for delta_n-1/S, nor does it determine the shifted factorial residue.
No all-order growth claim for v_n is being inferred from the finite data.

## 6. Quantitative growth of the unreduced cofactor normalization

This optional strengthening concerns the UNREDUCED cofactors from the
existing note. It is not a lower bound for the reduced denominator of r_n.

For n>=1, let

\[
G_{ij}=\frac1{(i+j+1)^3}-\frac1{(i+j+2)^3},\quad 0\le i,j<n,
\qquad L=\operatorname{lcm}(1,\ldots,2n).
\]

The cofactor sum is s_n=L^(3n) det(G). The measure of this Gram matrix is
dnu(t)=(1-t)(-log t)^2 dt/2. For 0<t<=1/2, the elementary inequality
-log t>=1-t gives dnu/dt>=1/16. If H_n is the n-by-n Hilbert matrix
1/(i+j+1), the Gram comparison and determinant monotonicity imply

\[
\det G\ge16^{-n}2^{-n^2}\det H_n.
\]

The finite Cauchy determinant identity gives

\[
\det H_n=\prod_{j=0}^{n-1}
 \frac1{(2j+1)\binom{2j}{j}^{\!2}}
\ge (2n)^{-n}2^{-2n^2+2n},
\]

because choose(2j,j)<=4^j. Hence

\[
\det G\ge\frac{2^{-3n^2-2n}}{(2n)^n}.
\]

For every integer m>=1, the estimate L_m=lcm(1,...,m)>=2^(m-1) follows
without a prime number theorem. For 0<=k<m, the integer
m*choose(m-1,k) divides L_m:
at each prime power q=p^a<=m, the contribution to its p-adic valuation is

\[
\lfloor m/q\rfloor-\lfloor k/q\rfloor-
\lfloor(m-1-k)/q\rfloor\in\{0,1\},
\]

and powers q>m contribute zero. Therefore each choose(m-1,k)<=L_m/m.
Summing the m binomial coefficients proves 2^(m-1)<=L_m.

Combining this with the determinant bound yields

\[
\boxed{s_n\ge\frac{2^{3n^2-5n}}{(2n)^n}.}
\]

With V_n=L^3s_n, the unreduced positive linear form obeys

\[
\boxed{V_n\delta_n>
\frac{2^{3n^2+n-3}}{(2n)^n(n+1)^2(n+2)^2}.}
\]

Thus the standard determinant/cofactor normalization already grows at
least exponentially in a positive constant times n^2. The exact
Wronskian identity in the existing cofactor note constrains cancellation
at particular primes; it does not, by itself, supply enough cancellation
or any required location of a factorial residue.

## 7. A limited obstruction to classical polynomial formulas

The actual orthogonality weight w(t)=(log t)^2/2 admits no nontrivial
polynomial Pearson equation (sigma*w)'=tau*w on (0,1). Indeed it would give

\[
(\tau-\sigma')\,t\log t=2\sigma.
\]

If tau-sigma'=0, this forces sigma=0. Otherwise it expresses log t as a
rational function. This is impossible near zero: a rational function has
a finite limit or a power pole, whereas log t has neither behavior.
The same obstruction holds after multiplying w by a nonzero rational
function R(t), on an interval where R is defined and nonzero. A Pearson
equation would imply

\[
\frac{2\sigma(t)}{t\log t}
=\tau(t)-\sigma'(t)-\sigma(t)\frac{R'(t)}{R(t)},
\]

whose right side is rational. If sigma is not identically zero, this makes
log t equal to a rational function on a nonempty subinterval. Differentiating
would make the derivative of a rational function equal to 1/t there, and
hence as a rational-function identity. This is impossible: at zero such a
derivative is either regular or has a pole of order at least two, while
1/t has a simple pole. If sigma=0, the equation forces tau=0 there.

This only rules out this particular route to classical orthogonal-
polynomial formulas. It does not deny the usual three-term orthogonal
recurrence, or prove that every possible arithmetic recurrence is absent.

## 8. Exact finite shifted-check witnesses

The probe computed every actual root of order 1<=n<=80 as a reduced
fraction U/V. For F=k!, set

\[
S=(n+1)^2(n+2)^2,\quad T=n^2(n+1)^2,\quad
R=F(US+V)\bmod(VS).
\]

The full shifted check passes exactly when

\[
\boxed{TR+FV(S-T)\le STV,}
\]

with the positivity guards automatic here. The following are the first
passing orders in the tested range:

| k | F=k! | First passing n | Digits in reduced V |
|---:|---:|---:|---:|
| 1 | 1 | 1 | 1 |
| 2 | 2 | 1 | 1 |
| 3 | 6 | 2 | 4 |
| 4 | 24 | 3 | 11 |
| 5 | 120 | 3 | 11 |
| 6 | 720 | 5 | 31 |
| 7 | 5040 | 7 | 57 |
| 8 | 40320 | 17 | 347 |
| 9 | 362880 | 17 | 347 |
| 10 | 3628800 | 36 | 1552 |

No witness for k=11 or k=12 was found through n=80. For k>=13 the
necessary interval-width guard fails throughout this range. These are
bounded computation statements, not predictions about subsequent orders.

Two manageable new rational readouts are

\[
r_5=\frac{1261192519455766544608793689103}
{1049837614620500278144089189000},
\]

\[
r_7=\frac{871666923850464886147909641055445343869278449957275677107}
{725287822196702257287907247282157072108302163803974841000}.
\]

For the selected passing witnesses, the full numerators, denominators,
shifted remainders, and nonnegative integer margins are retained in
[ZETA3_ARITHMETIC_WITNESSES.json](ZETA3_ARITHMETIC_WITNESSES.json); the note
does not print the much larger roots. The JSON also retains compact
metadata for all 80 searched orders. The corresponding repository script
is [tools/zeta3_determinant_probe.py](tools/zeta3_determinant_probe.py).

### Why the computation returns the actual roots

For a fixed maximal order N, choose L=lcm(1,...,2N), ell=L^3. Form the
integer bordered matrix

\[
A=\ell\begin{pmatrix}G_N&b\\b^{\mathsf T}&0\end{pmatrix},
\qquad b_i=(i+1)^{-3}.
\]

Symmetric Bareiss elimination is applied to the G block, retaining the
last row and column. After n pivots, its last diagonal entry is the
bordered determinant for the leading n-by-n G_n block, while the last
pivot is det(ell G_n). The Schur complement identity therefore gives

\[
-\frac{\text{last diagonal entry}}{\ell\cdot\text{last pivot}}
=b_n^{\mathsf T}G_n^{-1}b_n=r_n.
\]

Every fraction-free division was checked to have zero remainder; every
pivot was positive. The roots at orders 1 and 2 matched 8/7 and 4887/4105.
Independent exact solves of the normalized reciprocal-cube annihilation
system at n=5,7,17,36 reproduced the computed roots exactly. These
independent solves also checked every annihilation row and normalization.

All certificate decisions use integer arithmetic. The only preliminary
pruning condition is F(S-T)<=ST, which is necessary because R>=0.
No numerical value of zeta(3), known irrationality result, floating-point
decision, Lean execution, or external compiler result enters the probe.

### What these witnesses establish and leave open

Combined with the actual-root strict enclosure whose analytic integration
has the recorded dual native pass, each passing check gives a paper-level
exclusion of rational values whose denominators divide F. The exact finite
evidence reaches F=10!, and therefore excludes every rational denominator
at most 10. A Lean theorem identifying each large computed root and checking
its integer witness has not been created by this research task. The Python
results themselves are not promoted to Lean acceptance by the analytic pass.

## 9. Remaining arithmetic obligation

There is still no theorem forcing passes cofinally. In the existing
interface the remaining statement is

\[
G:\quad
\forall N\in\mathbb N,\ \exists k,n\in\mathbb N,\quad
N\le k,\quad 1\le n,\quad
\operatorname{shiftedDeterminantCheck}(k,n)=\mathrm{true}.
\]

The native-passed analytic integration supplies the strict enclosure;
its final irrationality theorem still takes G as an explicit argument.
The finite witnesses do not supply this universal statement.

The exact Ferguson identification establishes the published baseline for
these roots. The clearing bounds explain why their analytic convergence
does not by itself yield direct small integer forms. The primitive
cancellation formula and shifted-denominator restriction isolate further
arithmetic questions, but none proves the required asymptotic cancellation
or cofinal residue avoidance. A closure proof still needs a specific
property of the actual numerators, denominators, or factorial residues
that supplies G or a separately justified alternative.

## Sources and local dependencies

- Timothy Ferguson, *Rational Approximations via Hankel Determinants*,
  arXiv:2003.10616 (2020), Theorem 1, zeta example, and Table 2.
- Roger Apéry, *Irrationalité de zeta 2 et zeta 3*, Astérisque 61 (1979), 11–13.
- Peter M. W. Gill and Siu-Hung Chien, *Radial quadrature for
  multiexponential integrands*, J. Comput. Chem. 24 (2003), 732–740,
  DOI 10.1002/jcc.10211; logarithmic orthogonality and publisher reference 15.
- Existing project note
  [ZETA3_INDEPENDENT_DETERMINANT_B_TIER.md](ZETA3_INDEPENDENT_DETERMINANT_B_TIER.md),
  sections 2–4, for the actual definitions, Gram formula, cofactors, and
  discrete Wronskian.
- [Zeta3BetaAdmission.lean](../OddZetaConditional/Zeta3BetaAdmission.lean)
  and its dependencies, for the actual-root strict enclosure used here;
  recorded dual native analytic pass at source
  `546af6e9f3321f79d996a0de4e71e41eded00e26`.
- [tools/zeta3_determinant_probe.py](tools/zeta3_determinant_probe.py)
  and [ZETA3_ARITHMETIC_WITNESSES.json](ZETA3_ARITHMETIC_WITNESSES.json),
  for the bounded exact shifted-check computation. These are separate
  evidence from the native analytic result.

[Ferguson]: https://arxiv.org/pdf/2003.10616
[Apery]: https://www.numdam.org/item/AST_1979__61__11_0/
[Gill]: https://www.onlinelibrary.wiley.com/doi/abs/10.1002/jcc.10211

