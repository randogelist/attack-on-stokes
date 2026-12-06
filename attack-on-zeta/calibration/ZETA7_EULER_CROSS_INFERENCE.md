# Euler--Hankel cross-inference: degree escape and finite carry transport

Date: 6 December 2026  
Stage: B-Tier mathematical derivations; new statements are not Lean-checked  
Scope: the actual Euler--Hankel roots of zeta(7), their reduced denominators,
and the existing rounded-Euler carry family

## 1. Main result and evidence boundary

The cross-inference supplies a restriction on where the remaining arithmetic
admission can succeed. Let

$$
\alpha=\zeta(7),\qquad
\varepsilon_{J,m}=\alpha-\rho_{J,m},\qquad
q_{J,m}=\operatorname{den}(\rho_{J,m}),\qquad
\delta_{J,m}=\rho_{J+1,m}-\rho_{J,m}.
$$

The roots are exactly those of the existing rational Euler pencil; no
approximation family is substituted. For every sequence of indices with
J tending to infinity and m/J tending to zero, the paper results below give

$$
\frac{\log\delta_{J,m}}{J}\longrightarrow-\log2,
\qquad
\liminf\frac{\log q_{J+1,m}}{J}\ge\frac73\log2.
$$

Consequently:

$$
\boxed{
\liminf_{J\to\infty}
\frac1J\log\bigl(q_{J+1,m(J)}\delta_{J,m(J)}\bigr)
\ge\frac43\log2>0,
\qquad m(J)=o(J).
}
\tag{DE}
$$

Thus the adjacent test B*q*delta<1 fails eventually on every sublinear-degree
path, for every B>=1, even if B varies. In particular, increasing J at fixed
m cannot supply the cofinal admission.

Equivalently, there exist eta>0 and J0 such that no adjacent test succeeds
when J>=J0 and m<=eta*J. Otherwise choose successful pairs with J_n>=n and
m_n/J_n<=1/n, contradicting (DE). The same obstruction applies to the
original Chebyshev integer test, as proved in the arithmetic companion.

Proposed paper labels:

- ZETA7_EULER_SUBLINEAR_DEGREE_OBSTRUCTION.
- ZETA7_EULER_LINEAR_DEGREE_ESCAPE.
- ZETA7_ADJACENT_CHECK_TO_BOUNDED_CARRY_WINDOW.

These names label mathematical statements in this packet, not existing Lean
declarations. The prior conditional closure remains native-checked at source
e69c4083e092def1318ac7479bf0061af504f8cb, with one open AdjacentAdmission input.
No input is discharged by the new obstruction theorem, and no new native
request or dependency report is claimed here.

Complete proofs are split into:

- [Analytic edge](ZETA7_EULER_DEGREE_ESCAPE_ANALYSIS.md): uniform polynomial
  lower bounds and the exact exponential error rate for m=o(J).
- [Arithmetic edge and assembly](ZETA7_EULER_DEGREE_ESCAPE_ARITHMETIC.md):
  prime-pole survival, Jacobi determinant content, elementary prime estimates,
  denominator growth, and degree escape.

## 2. What is inherited from the checked Euler spine

The actual positive measure on 0<y<1/2 is

$$
d\nu(y)=\frac{64}{63\cdot720}
\frac{[-\log(1-2y)]^6}{1-y}\,dy.
$$

The constructed AX01 and AX02 give

$$
E_J=\alpha-L_J=\int y^J\,d\nu(y),
\qquad
\varepsilon_{J,m}
=\min_{\deg Q\le m,\ Q(1)=1}\int y^JQ(y)^2\,d\nu(y)>0.
$$

They also give the half-contraction and adjacent enclosure

$$
\varepsilon_{J+1,m}\le\varepsilon_{J,m}/2,
\qquad
\rho_{J+1,m}<\alpha\le\rho_{J+1,m}+\delta_{J,m}.
$$

The new results use these supplied statements. Their mathematical proofs
are independent of any hypothesis that alpha is irrational.

Source and native evidence:

- [Constructed variational model](https://github.com/randogelist/attack-on-stokes/blob/e69c4083e092def1318ac7479bf0061af504f8cb/attack-on-zeta/OddZetaConditional/Zeta7EulerVariationalConstruction.lean).
- [Supplied structural closure](https://github.com/randogelist/attack-on-stokes/blob/e69c4083e092def1318ac7479bf0061af504f8cb/attack-on-zeta/OddZetaConditional/Zeta7EulerStructuralClosure.lean).
- [Exact prior evidence](ZETA7_EULER_VARIATIONAL_CONSTRUCTION.json).

## 3. Direct identification with Shanks' transformation

Put d_n=L_(n+1)-L_n. With K_(J,m) the m-by-m matrix

$$
K_{J,m}=[d_{J+i+j}-d_{J+i+j+1}]_{0\le i,j<m},
\qquad
b_{J,m}=(d_J,\ldots,d_{J+m-1})^T,
$$

row and column differences in the actual pencil give

$$
\boxed{\rho_{J,m}=L_J+b_{J,m}^TK_{J,m}^{-1}b_{J,m}.}
$$

For m=0 this reads rho_(J,0)=L_J. The transformed matrix has top-left
entry X-L_J, off-diagonal entries -b, and lower block K. K is positive
definite because its entries are moments of (1-y)^2 y^J dnu.

Writing H_r(s_J) for the r-by-r Hankel determinant of a sequence s gives

$$
\boxed{
\rho_{J,m}
=\frac{H_{m+1}(L_J)}{H_m(\Delta^2L_J)}.
}
$$

This is exactly the classical Shanks transform applied to the present Euler
sequence. At m=1 it is Aitken's delta-squared formula. The identity follows
from the pencil at X=0 and its positive slope; the signs from
Delta^2 L=-(d_n-d_(n+1)) cancel. This identifies a standard transformation
directly, without claiming the general transformation is new.

Primary reference: [NIST DLMF 3.9.9--3.9.11](https://dlmf.nist.gov/3.9.iv).

## 4. The surviving-prime mechanism

For primes p>7 in the actual window

$$
\frac{J+2m}{2}<p\le J,
$$

the Euler data have a common leading pole:

$$
p^7L_J\equiv\frac{32}{63}\pmod p.
$$

The possible failure of that pole to survive in the transformed root is
controlled by the explicit positive integer

$$
\boxed{
S_m(J)=\sum_{k=0}^m2^k\binom mk\binom{J+m}{m-k}.
}
$$

The arithmetic companion proves

$$
p\nmid S_m(J)
\quad\Longrightarrow\quad
v_p(\rho_{J,m})=-7,
\quad\text{hence }p^7\mid q_{J,m}.
$$

For J>=m>=1,

$$
1\le S_m(J)
\le3^m\binom{J+m}{m}
\le\left(\frac{3e(J+m)}m\right)^m.
$$

Therefore log S_m(J)=o(J) whenever m=o(J). Only o(J) logarithmic prime
mass can be exceptional, while an elementary central-binomial argument
supplies at least (log2/3)J-o(J) prime mass in the surviving window.
The seventh-order poles give the denominator rate in Section 1.

The removal of the factor m! from the Jacobi numerator is essential. Bounding
the unreduced polynomial m!*S_m(J) would lose this full sublinear-degree
range. Also, p dividing S_m(J) means the leading-pole argument is inconclusive;
it does not itself prove denominator cancellation.

## 5. An exact integer version of the adjacent test

Write consecutive roots in lowest terms:

$$
\rho_{J,m}=p_0/q_0,\qquad
\rho_{J+1,m}=p_1/q_1,\qquad q_0,q_1>0.
$$

Their positive cross-determinant is the integer

$$
N_{J,m}=p_1q_0-p_0q_1\ge1.
$$

Then

$$
q_1\delta_{J,m}=\frac{N_{J,m}}{q_0},
\qquad
\boxed{\operatorname{AdjacentCheck}(B,J,m)
\iff B N_{J,m}<q_0.}
$$

This is an exact arithmetic reformulation, not an additional smallness
theorem. It identifies the quantity that a useful recurrence, divisibility,
or determinant-content result must control: the integer cross-determinant
relative to the preceding reduced denominator. The arithmetic companion
also gives the exact positive Hankel-minor formula for delta.

There is a corresponding finite prime statistic. Use the common integer
clearing and positive integers U, V, g defined in Section 8 of the arithmetic
companion. Its identity gives

$$
q_{J+1,m}\delta_{J,m}
=\frac{U_{J,m+1}U_{J+1,m}}{g_{J+1,m}V_{J,m}}.
$$

Define the finite sum

$$
\mathcal G_{J,m}
=\sum_{p\text{ prime}}
\left[
v_p(g_{J+1,m})+v_p(V_{J,m})
-v_p(U_{J,m+1})-v_p(U_{J+1,m})
\right]\log p.
$$

Unique factorization gives exactly

$$
\boxed{
\mathcal G_{J,m}=-\log(q_{J+1,m}\delta_{J,m}),
\quad
\operatorname{AdjacentCheck}(B,J,m)\iff\mathcal G_{J,m}>\log B.
}
$$

Consequently AdjacentAdmission is equivalent to unbounded positive values
of this specific arithmetic statistic. It is independent of the common
clearing multiple, since both numerator and denominator scale equally.
This gives an exact prime-valuation target for a proposed AHVR bridge.
It supplies no estimate on that statistic. In the excluded sublinear-degree
regime, the proved result is instead
limsup G_(J,m)/J <= -(4/3)log2.

## 6. A finite adjacent certificate gives a quantitative rational margin

Suppose B>=1 and one adjacent certificate succeeds. Write

$$
r_0=\rho_{J,m},\quad r_1=\rho_{J+1,m},\quad
r_2=\rho_{J+2,m},\quad q=\operatorname{den}(r_1),\quad
\delta=r_1-r_0,
$$

and define the exactly rational quantity

$$
\boxed{
\eta=\min\left\{r_2-r_1,\ \frac1{Bq}-\delta\right\}>0.
}
\tag{M}
$$

Then for every rational x whose reduced denominator is at most B,

$$
\boxed{|\alpha-x|\ge\eta.}
\tag{S}
$$

Proof. If x<=r1, then alpha>r2, so alpha-x>r2-r1>=eta. If x>r1=p/q
and x=a/b in lowest terms, the positive integer aq-bp gives
x-r1>=1/(bq)>=1/(Bq). Since alpha<=r1+delta, this yields
x-alpha>=1/(Bq)-delta>=eta. These cases prove (S).

The third rational root provides a positive margin even when x equals r1.
Every quantity in (M) is computable from finite rational Euler data.

## 7. Direct transport to a bounded carry search

Use the project's existing rounded Euler integers and carries:

$$
t_k=\left\lfloor k!L_{k^2}+\frac12\right\rfloor,
\qquad
c_k=t_{k+1}-(k+1)t_k.
$$

The existing checked theorem gives

$$
|k!\alpha-t_k|<\frac34,\qquad k\ge2.
$$

Fix N>=2 and apply Section 6 to one adjacent certificate at B=N!. Choose
any integer K>=N+1 such that

$$
4K!\eta\ge3.
$$

Then

$$
\boxed{\exists k\in\{N,\ldots,K-1\}:\ c_k\ne0.}
\tag{CW}
$$

Proof. If all those carries vanished, induction would give
t_K/K!=t_N/N!. The latter rational has denominator at most N!, so (S)
would put its distance from alpha at least eta. But

$$
\left|\alpha-\frac{t_N}{N!}\right|
=\left|\alpha-\frac{t_K}{K!}\right|
<\frac3{4K!}\le\eta,
$$

a contradiction.

This is a finite construction: for example

$$
K=\max\left\{N+1,\ \left\lceil\frac3{4\eta}\right\rceil\right\}
$$

suffices, since K!>=K for K>=1. A smaller K can be found by exact factorial
arithmetic. The existing nonzero-carry selector then yields an actual
diagonal Euler checker witness at k or k+1, and its residue equivalence
detects the same nonzero carry through the next rounded integer.

This transports a supplied finite certificate. It does not produce
certificates for larger B from one fixed B and does not prove a converse
from arbitrary carry witnesses to AdjacentAdmission.

Exact existing interfaces:

- [roundedEulerError_abs_lt_three_quarters](https://github.com/randogelist/attack-on-stokes/blob/ea4fe039258c43e48b7b57c83ca1645e03571297/attack-on-zeta/OddZetaConditional/Zeta7CarryEquivalence.lean).
- [roundedResidueCheck_succ_iff_carry](https://github.com/randogelist/attack-on-stokes/blob/ea4fe039258c43e48b7b57c83ca1645e03571297/attack-on-zeta/OddZetaConditional/Zeta7CarryArithmetic.lean).
- [Prior carry integration evidence](ZETA7_RESIDUE_NATIVE_WORK_CHECKS.json).

The new transport proof (CW) is on paper; the cited donor modules have their
own prior native evidence.

## 8. AHVRPNT and GP: the exact remaining identification

The inspected standing AHVRPNT donor quantifies critical-line zero-statistic
reconstruction for each primitive character and each compactly supported
continuous test. Its declaration does not supply a readout of S_m(J), the
reduced pencil gcd, the cross-determinant N_(J,m), or the finite valuation
statistic G_(J,m) above. It is explicitly a
user-admitted standing hypothesis in this donor module:

- [SharpAHVRPNT.lean](https://github.com/randogelist/attack-on-stokes/blob/3226f2a9e0e91fdad4a62f0b88f0a75675549361/attack-on-zeta/OddZetaConditional/Donors/SharpAHVRPNT.lean).

The inspected GP/HVR packet realizes a mixed energy as v*Gv with G positive
semidefinite, but its exact compatible readout and cofinal mixed-growth
estimate remain separate inputs:

- [Mixed GP/HVR paper](https://github.com/randogelist/attack-on-stokes/blob/3226f2a9e0e91fdad4a62f0b88f0a75675549361/attack-on-zeta-odd/B-Tier.txt).

The project also has an open prime-index carry target and other determinant
content calculations. They concern different readouts or polynomial
families. The needed transfer is an explicit identity with the actual
Euler pencil or a theorem bounding its primitive arithmetic data:

- [Existing AHVRPNT carry analysis](ZETA7_AHVRPNT_CARRY_BRIDGE.md).
- [Other-family square-content target](https://github.com/randogelist/attack-on-stokes/blob/3226f2a9e0e91fdad4a62f0b88f0a75675549361/Irrationality-snipa/ZETA7_SQUARE_BUDGET_AND_HIGHER_PADIC_CONTENT.txt).
- [Operator denominator admission](https://github.com/randogelist/attack-on-stokes/blob/3226f2a9e0e91fdad4a62f0b88f0a75675549361/Irrationality-operator/README.md).

Improving prime counts alone does not provide the required cancellation:
the proof above uses prime mass to establish a denominator obstruction.
A useful AHVR/GP bridge must address the actual arithmetic in the
unexcluded degree regime. No non-implication theorem about every possible
consequence of AHVRPNT is claimed; this is the exact interface gap in the
inspected sources.

## 9. Current frontier after cross-inference

The conditional formal closure is unchanged:

    AdjacentAdmission -> Irrational (oddZeta 3).

The additional paper results establish:

1. Cofinal adjacent witnesses cannot remain at bounded degree.
2. Along any successful witness sequence with J tending to infinity,
   liminf m/J is positive. Paths with bounded J and m tending to infinity
   remain unexcluded, as do paths with m comparable to J or larger.
3. The original Chebyshev admission has the same sublinear-degree obstruction.
4. A single adjacent witness at N! transfers to an explicit finite carry window.
5. The remaining arithmetic target has a primitive integer cross-determinant
   form and exact positive minor formulas.

No cofinal AdjacentAdmission witnesses are supplied. The following would be
useful next constructions: a uniform arithmetic analysis when m is comparable
to J; an exact compatible transfer from the other determinant-content
families; or formalization of the finite carry-transport bridge using the
already checked donors. The original project goal and native evidence
classification are unchanged.
