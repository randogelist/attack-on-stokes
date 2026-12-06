# Witness transport, reduced height, and exact rational exclusion

Branch: main  
Target: B-Tier  
Date: 2026-12-06

## Status and source boundary

This note proves two paper theorems connecting the actual anchored
reciprocal-cube approximants to the project's irrationality-operator
interfaces. A fixed rational Möbius map preserves the reduced
denominator-times-error quantity up to fixed constants. Separately,
strict rational intervals give finite denominator-exclusion certificates
without an upper bound on the approximants' reduced denominators.
Neither theorem establishes the missing all-denominator success condition
for the actual zeta value.

The source audit is pinned to attack-on-stokes commit
`1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf`, whose supplied tree is
`0d0f2369488dd9c3b09f781d7c743094d6472369`. No branch-state, CI-state,
or native execution was used for this note. Reading proof source is not
new native-work evidence. In particular, the new Frontier files describe
prepared source, and the actual cube-dilation theorem is still a paper
input to the conditional local-integrality bridge.

## 1. The actual approximation stream and the donor interfaces

Write x = zeta(3), let r_n be the unchanged reciprocal-cube determinant
root, and set

\[
R_n=\frac{16r_{2n}-r_n}{15},\qquad
A=R_1,\quad B=R_2,\quad D=B-A>0,
\]

\[
T_n=\frac{BR_n-AR_{2n}}D.
\tag{1.1}
\]

The actual-root error statements used below are

\[
\boxed{\frac1{540n^5}<x-T_n<\frac{600}{n^5}}
\qquad(n\ge1).
\tag{1.2}
\]

These are the statements `anchoredRoot_error_gt` and
`anchoredRoot_error_lt` in the pinned
[Zeta3AnchoredArithmeticBridge.lean](https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/attack-on-zeta/OddZetaConditional/Zeta3AnchoredArithmeticBridge.lean).
The same file keeps local-integrality assumptions explicit in
`anchoredRoot_locallyIntegral_of_residuals`; it does not assert an
unconditional native cube-dilation theorem.

The relevant donor statements have the following inputs.

| Pinned source | What it receives or proves | What it does not supply for T_n |
| --- | --- | --- |
| [Core.lean](https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/Irrationality-operator/Intermediate/Core.lean), `SmallIntegerForms` | For every positive epsilon, integers p,q with 0 < qx-p < epsilon | A conversion from unscaled real error to small integer error |
| [Edge01.lean](https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/Irrationality-operator/Intermediate/Edge01.lean), `E01_integer_form_soundness` | Small integer forms imply irrationality | A construction of those forms for the actual cube roots |
| [FrontierWitness.lean](https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/Irrationality-operator/Intermediate/FrontierWitness.lean) | Positive integer residuals bounded by K/(n+2)^2 give the small-form API; a nonzero integer residual below 1/m excludes denominator m | A bound on the integer residual obtained after clearing T_n |
| [FrontierMobius.lean](https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/Irrationality-operator/Intermediate/FrontierMobius.lean) | Exact residual identities and transport of already available small forms | Arithmetic improvement of the original stream merely by changing its target through a fixed map |
| [README.md](https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/Irrationality-operator/README.md), `AHVR_ARITHMETIC_DENOMINATOR_ADMISSION` | A spectral/resolvent criterion with explicit integer clearing and a small cleared error | A denominator or content theorem for the actual zeta approximants |
| [FAMILY_CERTIFICATE.md](https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/Irrationality-operator/FAMILY_CERTIFICATE.md) and [Bridge11.lean](https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/Irrationality-operator/Intermediate/Bridge11.lean) | Explicit small forms for the specified lacunary/cubic family | An identity identifying that constructed family with zeta(3) |

The latest extension document likewise preserves witnesses for its
specified constructed family; it does not identify that family with x.
See
[FRONTIER_EXTENSION_CANDIDATE.md](https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/Irrationality-operator/FRONTIER_EXTENSION_CANDIDATE.md).
No additional unidentified `NUMBER_FRONTIER_1` theorem is assumed here.

## 2. Exact reduced-height identity for a fixed Möbius map

### Theorem 2.1

Let x be real and let t_n = a_n/q_n be reduced rationals, where q_n > 0,
gcd(|a_n|,q_n) = 1, and t_n tends to x. Fix integers alpha, beta, gamma,
delta with

\[
\Delta=\alpha\delta-\beta\gamma\ne0,
\qquad \gamma x+\delta\ne0,
\qquad
M(t)=\frac{\alpha t+\beta}{\gamma t+\delta}.
\tag{2.1}
\]

For every n for which v_n is nonzero, define

\[
u_n=\alpha a_n+\beta q_n,\qquad
v_n=\gamma a_n+\delta q_n,\qquad
g_n=\gcd(|u_n|,|v_n|).
\]

Then the positive reduced denominator q'_n of M(t_n) is

\[
q'_n=\frac{|v_n|}{g_n},\qquad
g_n\mid |\Delta|,
\tag{2.2}
\]

and the exact identity is

\[
\boxed{
q'_n|M(x)-M(t_n)|
=\frac{|\Delta|}{g_n|\gamma x+\delta|}
  q_n|x-t_n|.}
\tag{2.3}
\]

In particular,

\[
\frac{q_n|x-t_n|}{|\gamma x+\delta|}
\le q'_n|M(x)-M(t_n)|
\le\frac{|\Delta|q_n|x-t_n|}{|\gamma x+\delta|}.
\tag{2.4}
\]

**Proof.** The denominator formula follows by reducing u_n/v_n and
making its denominator positive. Since v_n is nonzero, g_n is positive.
The adjugate identities give

\[
\delta u_n-\beta v_n=\Delta a_n,
\qquad
-\gamma u_n+\alpha v_n=\Delta q_n.
\]

Thus g_n divides both Delta*a_n and Delta*q_n. Choose integers h,k with
h*a_n+k*q_n=1. It follows that g_n divides Delta and hence |Delta|.
This proof also covers u_n=0.

Direct subtraction yields

\[
M(x)-M(t_n)
=\frac{\Delta(x-t_n)}
       {(\gamma x+\delta)(\gamma t_n+\delta)}.
\]

Now |v_n| = q_n*|gamma*t_n+delta|. Multiplication by |v_n|/g_n cancels
the second denominator exactly and proves (2.3). The bounds in (2.4)
follow from 1 <= g_n <= |Delta|. No irrationality premise was used.

### Poles and subsequences

Because gamma*t_n+delta tends to the nonzero number gamma*x+delta,
all sufficiently large n avoid the pole. Only this eventual tail is
needed. Consequently, for **every** unbounded subsequence n_j,

\[
q'_{n_j}|M(x)-M(t_{n_j})|\longrightarrow0
\quad\Longleftrightarrow\quad
q_{n_j}|x-t_{n_j}|\longrightarrow0.
\tag{2.5}
\]

Furthermore q'_n and q_n are comparable by positive constants for all
sufficiently large n: use

\[
\frac{q'_n}{q_n}=\frac{|\gamma t_n+\delta|}{g_n},
\qquad 1\le g_n\le|\Delta|.
\]

Absolute values are needed if the map reverses the side of
approximation. A nonzero integer residual can always be made positive
by negating both integer coefficients. The theorem does not require the
transformed approximants to approach from below.

### Two source specializations

For the HVR affine map M(t) = 3/4+t/16, take the matrix
(alpha,beta;gamma,delta) = (1,12;0,16). Then Delta=16 and

\[
q'_n|M(x)-M(t_n)|=\frac{q_n|x-t_n|}{g_n},
\qquad g_n\mid16.
\tag{2.6}
\]

For the rank-one map M(t) = t/(1+h*t), with fixed integer h, the matrix
is (1,0;h,1), Delta=1, and g_n=1. Thus

\[
q'_n|M(x)-M(t_n)|
=\frac{q_n|x-t_n|}{|1+h x|}.
\tag{2.7}
\]

For x>0 and h>=0 its pole is excluded independently by positivity.
By contrast, the source theorem `FM_denominator_ne_zero` derives pole
exclusion from `SmallIntegerForms x`; that theorem cannot be invoked
to obtain the missing zeta witness without first supplying its premise.

These identities strengthen the interpretation of the source's exact
unreduced residual formulas: reducing the transported rational does not
hide an unbounded gcd gain, because that gcd divides the fixed Delta.
Allowing the map or h to vary with n changes the target M_n(x).
Equations (2.5)--(2.7) do not rule out a genuinely different construction,
but a varying target cannot silently be treated as approximation to one
fixed number.

## 3. What small forms require from this particular T stream

Write T_n=a_n/q_n in lowest terms, q_n>0, and let e_n=x-T_n. From
(1.2),

\[
\frac{q_n}{540n^5}<q_ne_n<\frac{600q_n}{n^5}.
\tag{3.1}
\]

Thus, along every unbounded subsequence n_j,

\[
\boxed{q_{n_j}e_{n_j}\to0
\quad\Longleftrightarrow\quad
q_{n_j}/n_j^5\to0.}
\tag{3.2}
\]

Arbitrarily small positive forms obtained by clearing exactly T_n are
equivalent to the existence of such a subsequence. Indeed, each q_n e_n
is strictly positive, so a sequence of values tending to zero must leave
every finite set of indices. Conversely, the subsequence itself provides
the requested integers a_n,q_n. Any other nonzero integer pair
representing the same rational T_n is an integer multiple of the
reduced pair. It cannot give a smaller absolute residual.

Theorem 2.1 shows that a fixed nondegenerate integer Möbius transform
of this stream has exactly the same small-form frontier. This is a
statement about the specified approximation stream and its fixed
transforms. It is **not** a necessary condition for irrationality of x,
and it is not a necessary condition for every possible proof of that
irrationality. The next section gives a legitimate certificate format
which does not assume (3.2).

## 4. A complete finite rational-lattice certificate

Define the rational endpoints

\[
L_n=T_n+\frac1{540n^5},\qquad
U_n=T_n+\frac{600}{n^5},\qquad
W_n=U_n-L_n=\frac{323999}{540n^5}.
\tag{4.1}
\]

By (1.2), L_n<x<U_n, and both endpoints tend to x.

For positive integers m,n define the decidable rational comparison

\[
\boxed{C(m,n):\quad \lfloor mL_n\rfloor+1\ge mU_n.}
\tag{4.2}
\]

### Theorem 4.1: exact finite soundness

C(m,n) holds if and only if the open interval (L_n,U_n) contains no
number u/m with u an integer. In particular, if C(m,n) holds then x is
not u/m for every integer u.

**Proof.** The least integer strictly larger than mL_n is
floor(mL_n)+1. Therefore the open interval (mL_n,mU_n) contains an
integer exactly when this least integer is strictly less than mU_n.
Negation gives (4.2). Equality is accepted because the upper endpoint
is excluded. If mL_n itself is an integer, it is also excluded; the
next integer is still one unit above it.

### Exact remainder form and the existing checker

Choose any representation L_n=b_n/d_n with integer b_n and positive
integer d_n; lowest terms are unnecessary. Let

\[
\rho_{m,n}=m b_n\bmod d_n\in\{0,\ldots,d_n-1\}.
\]

Then Theorem 4.1 is equivalently the entirely integral test

\[
\boxed{
540n^5\rho_{m,n}+323999m d_n\le540n^5d_n.}
\tag{4.3}
\]

Indeed C(m,n) is equivalent to

\[
mW_n\le1-\{mL_n\}
=\frac{d_n-\rho_{m,n}}{d_n}.
\]

The gap on the right is 1, not 0, when mL_n is integral. This is exactly
the `RawConditions` pattern with

\[
(F,A_{\rm width},B_{\rm width},U,V)
=(m,323999,540n^5,b_n,d_n)
\]

in the pinned
[Zeta3RationalInterval.lean](https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/attack-on-zeta/OddZetaConditional/Zeta3RationalInterval.lean).
Its `rawCheck_sound` supplies the generic exclusion once the strict
interval and a passing test are given. This observation identifies a
concrete existing receiver; this note does not add a new Lean wrapper.

### Theorem 4.2: exact universal criterion

For these intervals, and more generally for any strict rational
intervals L_n<x<U_n with both endpoints tending to x,

\[
\boxed{
x\notin\mathbb Q
\quad\Longleftrightarrow\quad
\forall m\ge1\ \exists n\ge1\ C(m,n).}
\tag{4.4}
\]

If x is irrational, a stronger statement holds: for each fixed m,
C(m,n) holds for all sufficiently large n.

**Proof.** If x is irrational, mx is not an integer. Put
k=floor(mx). Both distances mx-k and k+1-mx are strictly positive.
Convergence of mL_n,mU_n to mx eventually puts the whole interval
(mL_n,mU_n) inside (k,k+1), proving eventual success. Conversely, if
x=u/m with m>0, strict containment L_n<x<U_n puts the integer u
inside (mL_n,mU_n) for every n. Hence C(m,n) fails for every n.

This equivalence is a sound certificate architecture. Using its
irrational-to-success direction to justify termination of a search for
the actual x would assume the desired conclusion. Width W_n tending
to zero alone does not determine the fractional parts in (4.3).
An independent proof must establish successful actual residues, or
construct a function n(m) and prove its tests pass.

For a finite denominator bound M, one may instead test m=M!. A pass
excludes all rationals whose reduced denominator divides M!, hence all
reduced denominators at most M. Consequently irrationality is also
equivalent to successes for unbounded factorial indices, with the
approximation index n free to vary. This is the quantifier structure of
the existing `CofinalShiftedCertificate` receiver in
[Zeta3DualCertificate.lean](https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/attack-on-zeta/OddZetaConditional/Zeta3DualCertificate.lean).
It does not prove a prescribed diagonal choice such as n=M!, and no
such diagonal conclusion is asserted here.

## 5. What a seeded negative witness could change

The paper in
[B-Tier-derived.txt](https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/Irrationality-snipa/B-Tier-derived.txt)
requires an actual-input identification, an integer-clearing rule,
a uniform normalized bound, and nonvanishing. A verified negative
seed is a finite endpoint of that complete argument; the sign of an
unrelated functional is not a rationality contradiction.

The concrete Niven construction in
[PI_SINGLE_NEGATIVE_L1_IRRATIONALITY.txt](https://github.com/randogelist/attack-on-stokes/blob/1996e8f8a15a0b1aab31dca3522e6bcfd9547bcf/Irrationality-snipa/PI_SINGLE_NEGATIVE_L1_IRRATIONALITY.txt)
uses rationality of its target a/b to construct a denominator-dependent
integer integral, proves positivity from its actual sine solution and
endpoint data, and proves that integer is below one by a uniform rule
depending on b. This is a legitimate route that need not first prove
a reduced-height estimate for an unrelated unconditional approximation
sequence.

For zeta(3), however, the corresponding actual differential equation,
endpoint identification, integer boundary identity, and uniform
smallness rule have not been supplied by this cross-inference. The
Euler identity for reciprocal-cube moments is an exact algebraic fact;
it is not by itself the missing Niven endpoint identity. Likewise,
positivity of a resolvent or a matrix minor does not make its value an
integer under a rationality hypothesis without an arithmetic adapter.
The cited source does not prove that a randomized or exhaustive search
must discover a suitable seed for every target.

## 6. A scoped countermodel for real rates and selected prime integrality

The gap is not eliminated by combining a fifth-order real error with
integrality at the moving prime. Here is an explicit rational-target
model, included only to delimit those properties.

Take x_0=6/5, set t_1=0, and for n>=2 put

\[
e_n=\begin{cases}
1/(n^5+1),&n\text{ prime},\\
1/[n^3(n^2+1)],&n\text{ composite},
\end{cases}
\qquad t_n=x_0-e_n.
\tag{6.1}
\]

For n>=2,

\[
\frac1{2n^5}\le e_n<\frac1{n^5},\qquad n^5e_n\longrightarrow1.
\]

Thus the coarse strict bounds (1.2) also hold for this model, including
n=1, and t_n>0 for n>=2. For every prime p other than 5, t_p belongs
to Z_(p), because its denominator divides 5(p^5+1).

Even the fixed-cofactor prime-denominator exponent alone can be
reproduced. Fix k>=2 and take primes p>max(k,5). Then kp is composite,
p does not divide k, and p does not divide (kp)^2+1. Therefore e_(kp)
has p-adic valuation -3, whereas x_0 has nonnegative p-adic valuation.
It follows that the reduced denominator of t_(kp) has p-adic valuation
exactly 3.

This model does **not** preserve the actual reciprocal-cube matrices,
annihilator identities, or the full local coset identity
T_(kp)-T_k/p^3 in Z_(p). It is not a counterexample to a future theorem
using those extra inputs. It proves only that the real error, selected
prime integrality, and that isolated denominator-exponent pattern are
insufficient on their own.

## 7. Exact present frontier

The pinned donor interfaces yield two valid ways to state the next
arithmetic obligation for the actual target.

1. **Small forms from this stream.** Prove that the reduced denominators
   of T_n satisfy q_n=o(n^5) along an unbounded subsequence, or otherwise
   construct genuinely different nonzero integer forms tending to zero.
   A fixed Möbius transform of T_n cannot change this stream's threshold.
2. **Denominator-wise exclusion.** Prove passing actual tests (4.3) for
   every m, or a cofinal factorial version, by a theorem using the actual
   arithmetic of the cube determinant. This route does not require the
   preceding reduced-height estimate, but its universal success has not
   been proved by generic interval soundness.

A third route, such as a denominator-dependent Niven construction,
would require its own actual-input arithmetic identity. The current
cross-inference supplies the exact transport and exclusion maps, not
that new identity. No independent irrationality closure is claimed.
