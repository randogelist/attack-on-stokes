# ZETA7_EULER_HANKEL_POSITIVE_APPROXIMATION

Date: 6 December 2026  
Stage: B-Tier theorem identification with a complete on-paper proof  
Repository package: attack-on-zeta  
Actual target: AttackOnZeta.oddZeta 3 = Re(riemannZeta 7)

This packet identifies the theorem to formalize first. Its foundational conclusion is an unconditional positive rational approximation theorem for the actual zeta value. The separate irrationality corollary has an explicit, presently open arithmetic input.

The natively checked conditional Lean endpoint is:

    AttackOnZeta.Zeta7EulerHankel.ZETA7_EULER_HANKEL_POSITIVE_APPROXIMATION

The declaration passed the native E07 work check at source c08b6e118703d4e277dc288fb4943522ee69621e with explicit moment, determinant, and Chebyshev bridge arguments. The actual moment implementation is now constructed and natively checked at source 65f83f2b6275fc8a0b161105ca616c990ec054b1; the determinant/variational bridge is now also constructed and natively checked at source e69c4083e092def1318ac7479bf0061af504f8cb; the Chebyshev trial bridge remains open. See the [AX02 construction](ZETA7_EULER_VARIATIONAL_CONSTRUCTION.md). The unconditional mathematical statement and its proof are given here. The [conditional spine](ZETA7_EULER_HANKEL_CONDITIONAL_SPINE.md) records the source, exact hypotheses, and separate arithmetic admission. The [native evidence](ZETA7_EULER_HANKEL_NATIVE_WORK_PASS.json) records the successful build and printed axiom dependencies; final certification is not established.

## 1. Exact objects and quantifiers

Let

$$
\alpha=\zeta(7)=\operatorname{Re}\zeta(7),\qquad \kappa=\frac{64}{63},
$$

and retain the existing Euler rational numbers, including $L_0=0$:

$$
L_J=\kappa\sum_{j=0}^{J-1}2^{-(j+1)}
       \sum_{r=0}^{j}(-1)^r\binom jr(r+1)^{-7}
       \quad(J\in\mathbb N).
$$

In the current package this is precisely
$(64/63)\,\mathrm{positiveEulerPartial}(J)\in\mathbb Q$.
The existing positiveEulerLower_readout identifies its real cast with
eulerNum(J)/eulerDen(J). No new approximation sequence is substituted for the Euler input.

For every $J,m\in\mathbb N$, with matrix indices $0\le i,j\le m$, define

$$
\Phi_{J,m}(X)=\det[X-L_{J+i+j}]\in\mathbb Q[X],
$$
$$
s_{J,m}=\Phi_{J,m}(1)-\Phi_{J,m}(0).
$$

Once the strict positivity of $s_{J,m}$ is proved, define the rational root

$$
\rho_{J,m}=-\frac{\Phi_{J,m}(0)}{s_{J,m}}.
$$

Thus the rational construction uses only the finite Euler data through index
$J+2m$. It does not evaluate $\alpha$ to define the root.

Let $C_m=T_m(3)$, where $T_m$ is the Chebyshev polynomial of the first kind.
These are positive integers determined by

$$
C_0=1,\quad C_1=3,\quad C_{m+2}=6C_{m+1}-C_m.
$$

Finally set $R=17+12\sqrt2=(3+2\sqrt2)^2$.

## 2. Main theorem

**ZETA7_EULER_HANKEL_POSITIVE_APPROXIMATION.**

For every $J,m\in\mathbb N$:

1. The determinant polynomial is affine with strictly positive slope:
   $
   \Phi_{J,m}(X)=\Phi_{J,m}(0)+s_{J,m}X,\qquad s_{J,m}>0.
   $
2. It has exactly one root, the explicitly defined rational number
   $\rho_{J,m}$.
3. Its error has the exact positive variational representation in Section 3.
4. The following quantitative bounds hold:
   $
   \boxed{
   0<\alpha-\rho_{J,m}
   \le \frac{\alpha-L_J}{C_m^2}
   \le \frac{64}{63\,2^J C_m^2}
   \le \frac{256}{63}\,2^{-J}R^{-m}.
   }
   $

The theorem includes $m=0$, where $\rho_{J,0}=L_J$.
It requires no irrationality, cofinality, denominator-growth, AHVRPNT, or RH premise.

### Exact positive error formula

Define

$$
d\mu(x)=\frac{(-\log x)^6}{720}\,dx,\qquad 0<x<1,
$$

and let $\nu$ be the pushforward of $\kappa(1+x)^{-1}d\mu(x)$ under
$y=(1-x)/2$. Put

$$
E_J=\alpha-L_J,\qquad H_{J,m}=[E_{J+i+j}]_{0\le i,j\le m},
\qquad {\bf1}=(1,\ldots,1)^T.
$$

Then

$$
\boxed{
\alpha-\rho_{J,m}
=\frac{1}{{\bf1}^T H_{J,m}^{-1}{\bf1}}
=\min_{\substack{Q\in\mathbb R[Y]\\\deg Q\le m,\ Q(1)=1}}
 \int_{(0,1/2)}y^J Q(y)^2\,d\nu(y)>0.
}
$$

Equivalently,

$$
\boxed{
\alpha-\rho_{J,m}
=\kappa2^{-J}
 \min_{\substack{P\in\mathbb R[X]\\\deg P\le m,\ P(-1)=1}}
 \int_0^1\frac{(1-x)^J P(x)^2}{1+x}\,d\mu(x).
}
$$

## 3. Complete on-paper proof

### 3.1 Rational moments and the actual target

Substitution $u=-\log x$ gives, for every $r\in\mathbb N$,

$$
\int_0^1x^r\,d\mu(x)
=\frac1{720}\int_0^\infty u^6e^{-(r+1)u}\,du
=\frac1{(r+1)^7}.
$$

In particular $\mu$ is a positive probability measure with density positive
throughout $(0,1)$. Expanding the alternating series, or using the standard
eta integral, gives

$$
\int_0^1\frac{d\mu(x)}{1+x}
=\sum_{n\ge1}\frac{(-1)^{n-1}}{n^7}
=\frac{63}{64}\zeta(7).
$$

The interchange is justified by
$\sum_{r\ge0}\int x^r\,d\mu=\zeta(7)<\infty$.
Therefore the resolvent value is exactly $\alpha$.

### 3.2 Exact Euler remainder

The finite binomial theorem gives

$$
\sum_{r=0}^{j}(-1)^r\binom jr(r+1)^{-7}
=\int_0^1(1-x)^j\,d\mu(x).
$$

The finite geometric sum consequently yields

$$
L_J
=\kappa\int_0^1
 \frac{1-((1-x)/2)^J}{1+x}\,d\mu(x).
$$

Subtracting from the actual-target identity proves

$$
E_J
=\kappa\int_0^1\frac{((1-x)/2)^J}{1+x}\,d\mu(x)
=\int_{(0,1/2)} y^J\,d\nu(y)>0.
$$

Moreover $E_J\le\kappa2^{-J}$. This recovers the existing enclosure while
also supplying strict nonvanishing and the exact moment representation.

### 3.3 Strict positivity of every shifted error matrix

For any nonzero vector $a=(a_0,\ldots,a_m)$, its polynomial
$Q(y)=\sum_{i=0}^m a_i y^i$ is nonzero. Since the measure has positive density
throughout the interval and a nonzero polynomial has finitely many roots,

$$
a^T H_{J,m}a=\int y^J Q(y)^2\,d\nu(y)>0.
$$

Thus $H_{J,m}$ is positive definite, invertible, and has positive determinant.
Also ${\bf1}^T H_{J,m}^{-1}{\bf1}>0$.

### 3.4 Affine determinant and rational root

Over the reals the determinant matrix is

$$
[X-L_{J+i+j}]
=H_{J,m}+(X-\alpha){\bf1}{\bf1}^T.
$$

The rank-one determinant formula gives

$$
\Phi_{J,m}(X)
=\det H_{J,m}
 \left(1+(X-\alpha){\bf1}^T H_{J,m}^{-1}{\bf1}\right).
$$

Hence its slope is strictly positive and the determinant is affine.
Because the original determinant has rational coefficients, its slope and
constant term are rational. Its unique root is exactly the rational formula
in Section 1. Solving this affine equation proves

$$
\alpha-\rho_{J,m}
=\frac1{{\bf1}^T H_{J,m}^{-1}{\bf1}}>0.
$$

Rationality of the root does not depend on knowing $\alpha$.

### 3.5 Variational identity

The constraint $Q(1)=1$ on a coefficient vector $a$ is
${\bf1}^Ta=1$. The minimum of $a^THa$ subject to this constraint, for a
positive definite $H$, is attained at

$$
a_*=\frac{H^{-1}{\bf1}}{{\bf1}^TH^{-1}{\bf1}}
$$

and equals $1/({\bf1}^TH^{-1}{\bf1})$. One may verify the minimum by writing
$a=a_*+v$, where ${\bf1}^Tv=0$; the cross term vanishes and $v^THv\ge0$.

Apply this to $H=H_{J,m}$ and use the squared-polynomial integral from
Section 3.3. Changing variables in the polynomial, $P(x)=Q((1-x)/2)$,
transforms $Q(1)=1$ to $P(-1)=1$ and gives the second exact formula.

### 3.6 Integer Chebyshev bound

Use the admissible trial polynomial

$$
Q(y)=\frac{T_m(4y-1)}{T_m(3)}.
$$

It equals $1$ at $y=1$, and $|T_m(4y-1)|\le1$ for $0\le y\le1/2$.
The variational identity therefore gives

$$
0<\alpha-\rho_{J,m}\le\frac{E_J}{C_m^2}.
$$

The Chebyshev recurrence establishes integrality of $C_m$. The closed form

$$
C_m=
\frac{(3+2\sqrt2)^m+(3-2\sqrt2)^m}{2}>0
$$

implies $C_m^{-2}\le4R^{-m}$. Combining this with
$E_J\le64/(63\,2^J)$ proves every displayed bound in the theorem.
All arguments include $m=0$.

## 4. Identification with the positive resolvent generator

For $J,n\in\mathbb N$, define the rational weighted moments

$$
M_{J,n}
=\int_0^1x^n(1-x)^J\,d\mu(x)
=\sum_{h=0}^{J}(-1)^h\binom Jh(n+h+1)^{-7}.
$$

For $m\ge1$, use indices $0\le i,j<m$ and define

$$
(b_{J,m})_i=M_{J,i},\qquad
(B_{J,m})_{ij}=M_{J,i+j}+M_{J,i+j+1}.
$$

This $B_{J,m}$ is the positive definite Gram matrix for
$(1+x)(1-x)^Jd\mu(x)$. Write every degree-at-most-$m$ polynomial
with $P(-1)=1$ uniquely as

$$
P(x)=1-(1+x)S(x),\qquad \deg S<m.
$$

If $c$ is the coefficient vector of $S$, the minimized integral is

$$
\int\frac{(1-x)^J}{1+x}\,d\mu-2b_{J,m}^Tc+c^TB_{J,m}c.
$$

Completing the square gives its minimizer $c=B_{J,m}^{-1}b_{J,m}$. Since
the first term, multiplied by $\kappa2^{-J}$, is $E_J$, we obtain

$$
\boxed{
\rho_{J,m}
=L_J+\kappa2^{-J}b_{J,m}^TB_{J,m}^{-1}b_{J,m}.
}
$$

For $J=0$ this is exactly the positive resolvent/Galerkin generator

$$
\rho_{0,m}=\kappa b_m^TB_m^{-1}b_m,\qquad
(B_m)_{ij}=(i+j+1)^{-7}+(i+j+2)^{-7}.
$$

The Euler determinant and resolvent descriptions therefore define the same
rational numbers. The weights and index ranges in this identification are
part of the theorem.

## 5. Exact first case

The Euler values are

$$
L_0=0,\qquad L_1=32/63,\qquad L_2=383/504.
$$

Consequently,

$$
\Phi_{0,1}(X)
=\det\begin{pmatrix}
X&X-32/63\\
X-32/63&X-383/504
\end{pmatrix}
=\frac{43}{168}X-\frac{1024}{3969}.
$$

Thus

$$
\rho_{0,1}=\frac{8192}{8127},\qquad
8127\,\zeta(7)-8192>0.
$$

This is an exact finite illustration of the general nonvanishing statement.
It does not supply the cofinal arithmetic condition below.

## 6. Separate finite certificate and irrationality corollary

Write each root in lowest terms:

$$
\rho_{J,m}=\frac{p_{J,m}}{q_{J,m}},\qquad
p_{J,m}\in\mathbb Z,\quad q_{J,m}\in\mathbb N_{>0}.
$$

For an integer $B\ge1$, define the entirely finite integer test

$$
\boxed{
\mathrm{HankelCheck}(B,J,m):
\quad 64Bq_{J,m}<63\,2^J C_m^2.
}
$$

**Finite denominator-exclusion theorem.** If this test holds, then
$\zeta(7)$ has no rational representation $A/b$ with
$A\in\mathbb Z$ and $1\le b\le B$.

Proof: under such a representation, strict positivity of the error gives

$$
q_{J,m}(\alpha-\rho_{J,m})
=\frac{Aq_{J,m}-bp_{J,m}}{b}
\ge\frac1b\ge\frac1B.
$$

The main theorem and the strict test instead give

$$
q_{J,m}(\alpha-\rho_{J,m})
\le\frac{64q_{J,m}}{63\,2^J C_m^2}<\frac1B,
$$

a contradiction.

Define the open arithmetic admission:

**ZETA7_EULER_HANKEL_DENOMINATOR_ADMISSION**

$$
\boxed{
\forall B\in\mathbb N,\ B\ge1,\quad
\exists J,m\in\mathbb N:\ \mathrm{HankelCheck}(B,J,m).
}
$$

The separate conditional receiver is:

**ZETA7_IRRATIONAL_OF_EULER_HANKEL_DENOMINATOR_ADMISSION**

$$
\boxed{
\mathrm{ZETA7\_EULER\_HANKEL\_DENOMINATOR\_ADMISSION}
\Longrightarrow \zeta(7)\notin\mathbb Q.
}
$$

For a hypothetical rational value with denominator $b$, instantiate the
admission at $B=b$ and apply finite exclusion. This completes the proof of
the conditional implication.

The admission is sufficient; it is not asserted equivalent to irrationality.
The Chebyshev upper bound may be too coarse for some approximants. No
cofinal witness family for this test has been established by the structural
argument.

A related sufficient asymptotic condition on the $J=0$ family is

$$
\liminf_{m\to\infty}q_{0,m}R^{-m}=0.
$$

The weaker exact-error condition
$\liminf_m q_{0,m}(\alpha-\rho_{0,m})=0$ also suffices by the same integer
separation argument. Neither condition is supplied here. Reduced denominators
and actual common-denominator heights must not be identified without a
cancellation proof.

## 7. Existing source interfaces and formalization order

The existing source inspected for this packet is commit
f66a5798fbeae07e548db84a3edd30011e779347. These are source dependencies, not
evidence that the new theorem has already been compiled.

| Existing source | Interface to reuse |
| --- | --- |
| [Zeta7EulerCertificate.lean](../OddZetaConditional/Zeta7EulerCertificate.lean) | Actual target via the package root; eulerNum, eulerDen, and denominator positivity |
| [Zeta7EulerEnclosure.lean](../OddZetaConditional/Zeta7EulerEnclosure.lean) | moment_integral, weight_integral, etaKernel_integral, partialKernel_integral, partialKernel_remainder, eulerLower_readout |
| [Zeta7PositiveEuler.lean](../OddZetaConditional/Zeta7PositiveEuler.lean) | Rational positiveEulerPartial and exact positiveEulerLower_readout |

The formal proof can retain the existing $t>0$ representation

$$
w(t)=t^6e^{-t}/720,\qquad y(t)=(1-e^{-t})/2
$$

instead of introducing a measure pushforward. The exact error is then

$$
E_J=\kappa\int_0^\infty
\frac{w(t)}{1+e^{-t}}\,y(t)^J\,dt.
$$

This uses the public remainder identity directly. The enclosure inequality
alone does not supply the moment representation.

Proposed preparation graph:

| ID | Exact mathematical obligation | Inputs |
| --- | --- | --- |
| E1 | Exact Euler remainder as a positive moment integral, including strict positivity | Existing Euler integral identities |
| E2 | Generic finite rank-one determinant and constrained quadratic minimum identities | Finite matrix algebra |
| E3 | Chebyshev trial polynomial, integer recurrence, and exterior-point bound | Polynomial identities |
| E4 | Positive small rational error excludes a bounded rational denominator | Integer separation |
| B1 | Actual shifted error Hankel matrix is positive definite | E1 |
| B2 | Rational affine determinant root and exact variational error | B1 + E2 |
| B3 | Main positive approximation theorem and resolvent identification | B2 + E3 |
| B4 | Finite HankelCheck soundness and conditional irrationality receiver | B3 + E4 |

Each mathematical argument is given in this packet. The conditional Lean assembly
with explicit open bridge inputs has passed its matching native check. The later moment construction now supplies the scalar identities, energy
readout and strict positivity, using public integral donors and rederived
integrability helpers. The generic determinant/minimum edges and actual Euler adapter
are now also constructed in the [AX02 packet](ZETA7_EULER_VARIATIONAL_CONSTRUCTION.md). The polynomial
trial bridge remains future work. See the [identity strengthening](ZETA7_EULER_IDENTITY_STRENGTHENING.md)
for the checked moment theorem and receiving refinements.

The existing nonalternating partial-zeta determinant family and the separate
Bernoulli/pole family use different moment data. Their positivity and matrix
techniques may be reused after explicit identification, but their roots and
receipts do not identify or verify this new Euler family.

## 8. Scope and evidence

- Mathematical stage: unconditional B-Tier proof of the structural theorem;
  B-Tier proof of the conditional arithmetic receiver.
- Open research input: actual witnesses for the quantified denominator admission.
- New Lean declaration: natively checked conditional source with explicit bridge inputs.
- Subsequent constructions: AX01 and AX02 are supplied by checked moment and
  determinant/variational theorems. The original route has two open inputs;
  the adjacent route has one sufficient arithmetic input. Its structural enclosure
  and finite exclusion now have no open structural hypotheses.
- Native work evidence: E07 build exit 0 at source c08b6e118703d4e277dc288fb4943522ee69621e.
- Native dependency reports: standard axioms for the explicit-argument receiver;
  exactly AX01–AX04 additionally for the optional wrapper.
- Final certification, database admission, and published theorem binary: not established.
- Broader repository project goal: unchanged.
- Workflow provenance: the recorded provider observed revision
  286f544daf68c3dbb0aba5f3493f105d92157d78 and current patch notes were read.
  The observed revision is not promoted to an adopted consumer pin.

## References

1. [DLMF 25.5.3: eta integral representation of the zeta function](https://dlmf.nist.gov/25.5.E3).
2. [DLMF 18.5.1: Chebyshev closed form](https://dlmf.nist.gov/18.5.E1).
3. [Existing Euler enclosure derivation](ZETA7_EULER_ENCLOSURE_CLOSURE.md).
4. [Existing fixed-depth factorial equivalence](ZETA7_DIAGONAL_EULER_EQUIVALENCE.md).
5. [Existing exact carry/residue route](ZETA7_RESIDUE_ARITHMETIC.md).

The displayed determinant, variational, and certificate derivations are given
explicitly above. This packet makes no claim of novelty relative to classical
positive-measure and rational approximation theory.
