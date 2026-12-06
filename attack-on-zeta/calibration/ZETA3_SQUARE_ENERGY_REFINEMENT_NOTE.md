# Zeta(3): square-energy refinements and their exact limitation

**Status:** paper derivation, not a new Lean module. This note uses the
current moment, Cauchy-comparison, annihilator, and beta-optimizer sources.
The additional formulas and telescoping identity below have not been
submitted as Lean declarations. No irrationality assumption, irrationality
measure, or cofinal arithmetic-success premise is used.

The analytic foundation has matching native work passes on workers 3 and 4
at source `546af6e9f3321f79d996a0de4e71e41eded00e26`; see
[the exact dual receipt](ZETA3_ANALYTIC_DUAL_NATIVE_PASS.json). This does not
cover the additional paper formulas in this note. The accompanying
[exact rational probe](tools/zeta3_square_energy_probe.py) performs finite
rational linear algebra only; it does not evaluate zeta(3) or invoke Lean.

## 1. Notation and existing interfaces

For dimension m and a>0, write

\[
C_a=\left(\frac1{i+j+a}\right)_{0\le i,j<m},\qquad
S_a=C_a^{\odot2},\qquad V_a=C_a^{\odot3},
\]
\[
T^{[s]}=\left(\zeta(3)-H^{(3)}_{i+j+s}\right)_{i,j<m}
       =\sum_{k=s+1}^{\infty}V_k,\qquad
B_m=\tfrac12 C_1\odot C_2.
\]

Dimensions are supplied by the vectors on which these matrices act.
For symmetric A, let q_A(u)=u^T A u. Matrix inequalities mean inequalities
of quadratic forms.

At order n, let c=c_n in Q^(n+1) be the actual normalized reciprocal-cube
annihilator, r_n the existing determinant root, and e_n=zeta(3)-r_n. Then

\[
\sum_i c_i=1,\qquad e_n=q_{T^{[0]}}(c)
   =\min_{\sum_i u_i=1}q_{T^{[0]}}(u).
\]

For n>=1, let d=d_(n-1) in Q^n be the comparison beta optimizer:

\[
\sum_i d_i=1,\quad B_nd=\lambda_{n-1}\mathbf1,\quad
\lambda_k=\frac1{(k+1)^2(k+2)^2}.
\]

The c and d vectors are different objects.

| Existing namespace and theorem | Use |
|---|---|
| Zeta3MomentQuadratic.coefficients_sum | c is normalized and nonzero |
| Zeta3MomentQuadratic.energy_coefficients | the actual energy at c is e_n |
| Zeta3MomentQuadratic.energy_normalized_minimum | normalized test vectors give upper bounds |
| Zeta3MomentQuadratic.energy_normalized_completion | the test-vector excess is an exact rational quadratic form |
| Zeta3MomentSeries.cubeEnergy_hasSum | scalar convergence of shifted cube-energy sums |
| Zeta3MomentSeries.lower_square_bound m s u | (1/2)q_(S_(s+1))(u) <= q_(T^[s])(u) |
| Zeta3MomentSeries.upper_square_bound m s hs u | q_(T^[s])(u) <= (1/2)q_(S_s)(u), when s>0 |
| Zeta3MomentSeries.quadratic_cons_zero | prefixing zero shifts the actual moment by exactly 2 |
| Zeta3CauchyComparison.lower_remainder_posDef | the lower cube/square one-step remainder is positive definite |
| Zeta3CauchyComparison.upper_remainder_posDef | the upper cube/square one-step remainder is positive definite |
| Zeta3CauchyComparison.lower_beta_gap_posDef | (1/2)S_1 - B_m is positive definite |
| Zeta3CauchyComparison.upper_beta_gap_posDef | B_m - (1/2)S_2 is positive definite |
| Zeta3BetaOptimizer.residue_partial_fraction | the finite rational transform of the beta coefficients |
| Zeta3BetaOptimizer.beta_optimizer_exists | normalized beta optimizer at every finite order |
| Zeta3BetaMinimum.beta_normalized_minimum | q_B(c) >= lambda_n |
| Zeta3BetaMinimum.beta_energy_eq | q_B(d) = lambda_(n-1) |

## 2. Strict square bounds from one tail split

The existing limiting square inequalities are non-strict. Strictness
requires only the exact one-term identity

\[
T^{[s]}=V_{s+1}+T^{[s+1]}.
\tag{2.1}
\]

This follows entrywise from the harmonic successor identity, or from the
already convergent cube series. Apply the lower square bound to its tail:

\[
T^{[s]}\succeq V_{s+1}+\tfrac12S_{s+2}
=\tfrac12S_{s+1}
+\underbrace{[V_{s+1}-\tfrac12(S_{s+1}-S_{s+2})]}_{\text{positive definite}}.
\]

Thus, for u nonzero,

\[
\boxed{\tfrac12q_{S_{s+1}}(u)<q_{T^{[s]}}(u).}
\tag{2.2}
\]

For s>0, the upper square bound on the tail gives

\[
T^{[s]}\preceq V_{s+1}+\tfrac12S_{s+1}
=\tfrac12S_s
-\underbrace{[\tfrac12(S_s-S_{s+1})-V_{s+1}]}_{\text{positive definite}},
\]

so

\[
\boxed{q_{T^{[s]}}(u)<\tfrac12q_{S_s}(u)\quad(s>0,\ u\ne0).}
\tag{2.3}
\]

All strictness comes from existing finite positive-definite remainders.

Define rational endpoints

\[
L_n^{\rm sq}=\tfrac12q_{S_1}(c_n),\qquad
U_n^{\rm sq}=\tfrac12q_{S_2}(d_{n-1}).
\]

Equation (2.2) gives the strict lower bound. Prefix d with zero; the vector
v=(0,d) is normalized, and the moment minimum and (2.3) give

\[
e_n\le q_{T^{[0]}}(v)=q_{T^{[2]}}(d)<U_n^{\rm sq}.
\]

The positive beta gaps and exact beta minimum now prove

\[
\boxed{\lambda_n<L_n^{\rm sq}<e_n<U_n^{\rm sq}<\lambda_{n-1}.}
\tag{2.4}
\]

Direct square endpoints therefore work; midpoints with the old endpoints
are unnecessary. The old width is

\[
W_n^{\rm old}
=\lambda_{n-1}-\lambda_n
=\frac4{n^2(n+1)(n+2)^2}.
\tag{2.5}
\]

## 3. Closed formula for the improved upper endpoint

Fix n>=1 and put a=n(n+1), lambda=a^(-2), gamma=a+1. Define

\[
P(z)=\prod_{r=1}^{n+1}(z-r),\qquad
Q(z)=\prod_{i=0}^{n-1}(z+i),\qquad F(z)=P(z)/Q(z).
\]

The finite residue construction gives

\[
R(z):=\sum_{i=0}^{n-1}\frac{d_i}{z+i}
   =2\lambda(F(z)-z+\gamma),\qquad z>0,
\tag{3.1}
\]
\[
d_i=2\lambda(-1)^{n-1-i}
   \frac{(n+i+1)!}{i!^2(n-1-i)!}.
\tag{3.2}
\]

The factorial formula is just P(-i) divided by the product of the other
negative-node differences, then multiplied by 2 lambda.

Differentiate the finite rational identity. At z=j+2, for 0<=j<n,
P(z)=0 and

\[
F'(j+2)=(-1)^{n-1-j}
 \frac{(j+1)!^2(n-1-j)!}{(n+j+1)!},
\qquad d_jF'(j+2)=2\lambda(j+1)^2.
\tag{3.3}
\]

No infinite differentiation occurs. All evaluation points avoid the
denominator zeros. Since q_(S_2)(d)=-sum_j d_j R'(j+2),

\[
U_n^{\rm sq}
=\lambda\left(1-2\lambda\sum_{j=1}^n j^2\right)
=\lambda\left(1-\frac{2n+1}{3n(n+1)}\right).
\]

Consequently,

\[
\boxed{U_n^{\rm sq}=\frac{3n^2+n-1}{3n^3(n+1)^3},}
\tag{3.4}
\]
\[
\lambda_{n-1}-U_n^{\rm sq}
=\frac{2n+1}{3n^3(n+1)^3}\sim\frac2{3n^5}.
\tag{3.5}
\]

This endpoint needs no double-sum evaluation.

## 4. An exact telescoping inequality

For a positive real parameter t, set

\[
R_t^+=\tfrac12(S_t-S_{t+1})-V_{t+1},\qquad
H_t=\tfrac12C_t\odot C_{t+1}\odot C_{t+2}.
\]

The following finite matrix identity holds:

\[
\begin{aligned}
R_t^+-(H_t-H_{t+1})
={}&5\,C_{t+1}^{\odot3}\odot C_{t+2}\odot C_{t+3}\\
&+10\,C_t\odot C_{t+1}^{\odot3}\odot C_{t+2}\odot C_{t+3}\\
&+3\,C_t^{\odot2}\odot C_{t+1}^{\odot3}\odot C_{t+2}\odot C_{t+3}.
\end{aligned}
\tag{4.1}
\]

At an entry put x=i+j+t. The identity reduces to

\[
\frac{3x+1}{2x^2(x+1)^3}
-\frac3{2x(x+1)(x+2)(x+3)}
=\frac{5x^2+10x+3}{x^2(x+1)^3(x+2)(x+3)}.
\]

Splitting this numerator gives exactly the three positive Hadamard
products above. Every factor C_(t+j) is a positive-definite shifted Cauchy
matrix for t>0. Repeated Hadamard products, positive scalar multiples and
sums preserve positive definiteness by the same Cauchy/Schur argument
already used in CauchyComparison. This is a quadratic-form argument, not
an inference from entrywise positivity.

Sum for t=2,...,N. The H terms telescope. For fixed u, existing scalar
cube convergence and the square boundary limit give

\[
\sum_{t=2}^{N}q_{R_t^+}(u)
\longrightarrow \tfrac12q_{S_2}(u)-q_{T^{[2]}}(u).
\]

Also q_(H_(N+1))(u) tends to zero: its absolute value is at most
(sum_i |u_i|)^2/[2(N+1)^3]. Therefore

\[
\boxed{\tfrac12S_2-T^{[2]}\succeq H_2
=\tfrac12C_2\odot C_3\odot C_4.}
\tag{4.2}
\]

This is strict on nonzero vectors: if D_t is the difference in (4.1),
every partial sum for N>=2 has energy at least q_(D_2)(u)>0 for a fixed
nonzero u. That fixed positive lower bound survives the limit.

## 5. Exact optimizer energy of the retained positive gap

Let

\[
K_n=q_{H_2}(d_{n-1})
=\frac12\sum_{i,j=0}^{n-1}
 \frac{d_id_j}{(i+j+2)(i+j+3)(i+j+4)}.
\]

The finite partial fraction identity

\[
\frac1{x(x+1)(x+2)}
=\frac12\left(\frac1x-\frac2{x+1}+\frac1{x+2}\right)
\]

and (3.1) give

\[
K_n=\frac{\lambda}{2}\sum_{j=0}^{n-1}d_j
 [F(j+2)-2F(j+3)+F(j+4)].
\tag{5.1}
\]

All but the last two summands vanish because F is zero at 1,...,n+1.
For n>=2, set

\[
A=F(n+2)=\frac{(n+1)!^2}{(2n+1)!},\qquad
B=F(n+3)=\frac{(n+2)!^2}{(2n+2)!}.
\]

Then

\[
K_n=\frac{\lambda}{2}
 [d_{n-2}A+d_{n-1}(B-2A)],
\]
\[
\frac{d_{n-2}}{d_{n-1}}=-\frac{(n-1)^2}{2n},\qquad
\frac BA=\frac{(n+2)^2}{2(n+1)},\qquad
d_{n-1}A=\frac2{2n+1}.
\]

The remaining bracket simplifies to

\[
-\frac{(n-1)^2}{2n}
+\frac{(n+2)^2}{2(n+1)}-2
=\frac{n(n+1)-1}{2n(n+1)}.
\]

For n=1, directly d=(1) and K_1=1/48, agreeing with the same formula.
Thus, for every n>=1,

\[
\boxed{
K_n=\frac{n(n+1)-1}{2[n(n+1)]^3(2n+1)}
\sim\frac1{4n^5}.
}
\tag{5.2}
\]

## 6. The square interval does not gain a power

Let W_n^sq=U_n^sq-L_n^sq. Decompose the width:

\[
W_n^{\rm sq}
=[U_n^{\rm sq}-q_{T^{[2]}}(d)]
+[q_{T^{[2]}}(d)-e_n]+[e_n-L_n^{\rm sq}].
\]

The middle term is nonnegative by the moment minimum. The last is positive
by (2.2). The first is at least K_n by (4.2). Therefore

\[
\boxed{
K_n<W_n^{\rm sq}
<\frac4{n^2(n+1)(n+2)^2}.
}
\tag{6.1}
\]

Using a=n(n+1)>=2, a<=2n^2, and 2n+1<=3n yields

\[
\boxed{\frac1{48n^5}<W_n^{\rm sq}<\frac4{n^5}\quad(n\ge1).}
\tag{6.2}
\]

Thus W_n^sq is Theta(n^-5). This is a proved exponent statement, not an
inference from numerical data. The square refinement improves constants
and finite tests; it does not change the width exponent.

The conclusion applies to this square interval. It does not rule out a
power gain from further, potentially order-dependent refinements.

### A further explicit upper refinement

Retaining the positive gap (4.2) gives another strict rational endpoint:

\[
e_n<U_n^{\rm sq}-K_n
=\boxed{\frac{a(12n-5)+1}{6a^3(2n+1)}},
\qquad a=n(n+1).
\tag{6.3}
\]

The no-power theorem (6.2) does not by itself determine the width exponent
after subtracting K_n.

## 7. Exact rational examples already computed

The probe solves the defining normalized annihilator equations over Q,
and uses explicit rational beta coefficients. It checks all those finite
defining equations exactly before evaluating quadratic forms. No numerical
zeta value or irrationality fact is used.

At order 1,

\[
c_1=(-1/7,8/7),\quad d_0=(1),\quad
L_1^{\rm sq}=37/882,\quad U_1^{\rm sq}=1/8,\quad
W_1^{\rm sq}=293/3528.
\]

At order 2,

\[
c_2=(217,-4104,7992)/4105,\quad
L_2^{\rm sq}=7840189/842551250,\quad U_2^{\rm sq}=13/648.
\]

The decimals below display exact rational results. They are not
precision-based proofs. The [finite output](ZETA3_SQUARE_ENERGY_WITNESSES.json)
retains the exact upper and gap values, with finite checks of (3.4), (5.2),
and (6.3) at the displayed orders and at 3, 6, and 12.

| n | W_square / W_old | n^5 W_square |
|---:|---:|---:|
| 1 | 0.37372449 | 0.08304989 |
| 2 | 0.51630874 | 0.34420583 |
| 4 | 0.56683033 | 0.80615869 |
| 8 | 0.57978323 | 1.31932896 |
| 16 | 0.58106965 | 1.72843958 |
| 24 | 0.58047267 | 1.89927911 |

No limiting constant for this ratio or for n^5 W_square is asserted.

## 8. Repeated cube/square refinement at a finite cutoff

A systematic rational hierarchy uses the actual annihilator itself.
Fix n and R>=1. Set

\[
A_{n,R}=\sum_{k=1}^{R}q_{V_k}(c_n),
\]
\[
L_{n,R}=A_{n,R}+\tfrac12q_{S_{R+1}}(c_n),\qquad
U_{n,R}=A_{n,R}+\tfrac12q_{S_R}(c_n).
\]

The exact tail split and strict square bounds prove

\[
\boxed{L_{n,R}<e_n<U_{n,R},}
\tag{8.1}
\]
\[
W_{n,R}=\tfrac12q_{S_R-S_{R+1}}(c_n)>0.
\tag{8.2}
\]

Writing M_n=sum_i |c_(n,i)|, the entrywise difference bound gives

\[
W_{n,R}\le M_n^2/R^3.
\tag{8.3}
\]

For fixed n, finite-sum passage to the limit and normalization give the
sharper asymptotic

\[
\lim_{R\to\infty}R^3W_{n,R}
=\left(\sum_i c_{n,i}\right)^2=1.
\tag{8.4}
\]

Thus each individual enclosure can be made arbitrarily tight. A useful
bound uniform in n and growing R needs additional control of the
annihilator's signed coefficients or polynomial. Estimate (8.3) alone
supplies no favorable such control.

One can also subtract the exact rational variational excess from an
upper test. For v=(0,d), the existing completion identity gives

\[
q_{T^{[2]}}(d)-e_n=q_{M_n(0)}(v-c_n)\ge0.
\]

Subtracting this rational quantity improves any upper estimate obtained
from d. It supplies no selected-factorial-residue theorem.

## 9. Arithmetic benefit and remaining obstruction

The finite consequences are concrete:

1. The square interval and (6.3) provide smaller rational intervals for
   the unchanged roots.
2. The general rational-interval checker can use these endpoints after
   clearing their explicit positive denominators.
3. The cutoff hierarchy can refine an inconclusive individual check
   without a numerical approximation to zeta(3).

None proves that checks succeed cofinally.

For fixed c_i=A_i/S, a straightforward common denominator for the cutoff
endpoints divides

\[
2S^2\operatorname{lcm}(1,\ldots,R+2n+1)^3.
\]

This unreduced clearing grows at least exponentially in R, whereas the
fixed-n width is asymptotic to R^-3. This enclosure and unreduced clearing
therefore give no bound tending to zero for the resulting integer linear
forms. Substantial reduced-denominator cancellation, if available,
would be an additional arithmetic theorem; positive matrix comparisons
do not establish it.

The factorial-cell obstruction remains visible directly. If the actual
target were p/q and q divided the factorial multiplier F, then every
valid strict interval for the target, however narrow, would still contain
the integer Fp/q after scaling by F. A sound exclusion checker could not
accept that interval. Cofinal success therefore needs additional
structure of the actual deterministic rational endpoints or residues.
Narrowing the analytic interval alone does not establish that property.

**Result:** there is a rigorous finite refinement and an exact
quantitative limitation. The direct square interval has width
Theta(n^-5). Positive rational remainders and finite cutoffs offer further
finite improvements; independent arithmetic cofinality remains open.

