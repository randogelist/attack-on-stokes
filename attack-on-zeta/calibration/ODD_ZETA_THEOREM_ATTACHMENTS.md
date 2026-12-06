# Odd-zeta attachments to the existing theorem set

Further development: [the exact equivalence chain](ODD_ZETA_EQUIVALENCE_CHAIN.md)
constructs a rational positive definite Gram matrix with minimum equal to the
adjacent gap. It identifies the same arithmetic admission with integer
cross-numerator decay, exact GGH packet-score saturation, a spectral edge in
every odd-index sector, and one monotone rational exhaustion sequence.

## Scope and evidence

This note records mathematical adapters and the declarations they can consume.
The reviewed source snapshot is
`randogelist/attack-on-stokes@6fc1f88596335383180a6a02d06c9a41c681fcca`.
The accompanying opt-in modules are:

- [UniformAdjacentAdmission.lean](../OddZetaConditional/UniformAdjacentAdmission.lean).
- [Zeta7UniformGramAttachment.lean](../OddZetaConditional/Zeta7UniformGramAttachment.lean).

**PREPARED_SOURCE:** these new proof bodies have been inspected statically;
no Lean/Lake execution, native compiler result, kernel audit, or final
certification is claimed. Existing theorem declarations below are identified
from source, without promoting historical evidence to a different revision.
The analytic adapters in this note are mathematical derivations, not a claim
that their entire constructions have already been formalized in Lean.

The project goal remains the existing all-dimensions, both-domains MMSM goal.
The atomic probability model below is a separate arithmetic instantiation of
generic modules; it does not alter the canonical Gaussian law or the NSE goal.

## 1. The exact uniform arithmetic attachment

Fix an odd integer \(s=2m+1\ge3\), and set
\[
c_s=(1-2^{1-s})^{-1}.
\]
Define the literal rational Euler sums
\[
L_J^{(s)}
=c_s\sum_{j=0}^{J-1}2^{-j-1}
 \sum_{r=0}^{j}(-1)^r\binom jr(r+1)^{-s}.
\]
The Euler expansion and the integral
\[
(r+1)^{-s}
=\frac1{(s-1)!}\int_0^1x^r(-\log x)^{s-1}\,dx
\]
give
\[
E_J^{(s)}:=\zeta(s)-L_J^{(s)}
=\int_0^{1/2}y^J\,d\mu_s(y).
\]
Here \(\mu_s\) is the pushforward under \(y=(1-x)/2\) of
\[
\frac{c_s}{(s-1)!}\frac{(-\log x)^{s-1}}{1+x}\,dx,
\qquad 0<x<1.
\]
It is positive, has support throughout \((0,1/2)\), and has total mass
\(\alpha_s=\zeta(s)\). Thus \(0<E_J^{(s)}\le2^{-J}\zeta(s)\).
The common bound \(1<\zeta(s)<5/4\) follows, for example, by comparing the
tail of \(\sum k^{-3}\) with its decreasing integral.

For \(n\ge1\), write
\[
H_{s,J,n}=[E_{J+i+j}^{(s)}]_{0\le i,j<n},\quad
L_{s,J,n}=[L_{J+i+j}^{(s)}]_{0\le i,j<n},\quad
u=(1,\ldots,1)^\top.
\]
Then \(H=\alpha_suu^\top-L\) is positive definite: its quadratic form is
the integral of \(y^J|\sum_i a_i y^i|^2\), and a nonzero polynomial cannot
vanish throughout this support.

The rational pencil
\[
\Phi_{s,J,n}(X)=\det[X-L_{J+i+j}^{(s)}]
\]
has degree exactly one. Indeed,
\[
\Phi_{s,J,n}(X)
=\det H\left(1+(X-\alpha_s)\mathcal K_{s,J,n}\right),
\qquad
\mathcal K_{s,J,n}=u^\top H^{-1}u>0.
\]
Its rational root \(\rho_{s,J,n}\) satisfies
\[
e_{s,J,n}:=\zeta(s)-\rho_{s,J,n}
=\frac1{\mathcal K_{s,J,n}}
=\min_{u^\top a=1}a^\top H_{s,J,n}a>0.
\]
Let \(q_{s,J,n}\) be the positive reduced denominator of this root.

Since \(0<y<1/2\), an attained minimizer at \(J\) is an admissible trial at
\(J+1\), giving
\[
0<e_{s,J+1,n}\le\frac12e_{s,J,n}.
\]
Consequently the entirely rational gap
\[
\delta_{s,J,n}:=\rho_{s,J+1,n}-\rho_{s,J,n}
=e_{s,J,n}-e_{s,J+1,n}
\]
satisfies
\[
0<e_{s,J+1,n}\le\delta_{s,J,n},\qquad
\frac12e_{s,J,n}\le\delta_{s,J,n}\le e_{s,J,n}.
\]

The sufficient uniform arithmetic provider is
\[
\tag{U}
\forall m\in\mathbb N,\ m\ge1\ \forall B\in\mathbb N,\ B\ge1\
\exists J\ge0,\ n\ge1:\quad
Bq_{2m+1,J+1,n}\delta_{2m+1,J,n}<1.
\]
It is exactly equivalent to
\[
\tag{G}
\forall m\ge1:\quad
\sup_{J,n}
\frac{\mathcal K_{2m+1,J,n}}
     {q_{2m+1,J+1,n}}
=+\infty.
\]
The two-sided gap estimate proves this: the products \(q\delta\) and
\(qe_J=q/\mathcal K\) differ by a factor between \(1/2\) and \(1\).
In the quantified admission proof, request the gap certificate at \(2B\)
to obtain the previous-error certificate at \(B\).

**The index pairing is essential:** this equivalence uses the denominator
of the next root and the inverse Gram gain of the previous section. No
comparison between adjacent reduced denominators is assumed.

If \(\zeta(s)=a/b\) and the advanced root is \(p/q\), a certificate with
\(B=b\) yields
\[
0<aq-bp=bq(\zeta(s)-p/q)\le bq\delta<1,
\]
contradicting integrality. Thus (U) implies irrationality for every odd
\(s\ge3\). A certificate for a single \(B\) excludes only denominators at
most \(B\). No equivalence between (U) and irrationality of the target is
asserted.

This is the most economical proposed attachment:
**the arithmetic theorem must make inverse Gram gain outgrow the actual
reduced denominator along suitable sections.**

## 2. Existing source receivers and the new opt-in bridge

The following source declarations already fit the finite-dimensional part.

| Source | Exact declaration | Role |
|---|---|---|
| [PositiveQuadraticMinimum](../OddZetaConditional/PositiveQuadraticMinimum.lean) | `normalized_minimum_lower`, `normalized_minimum_attained` | Positive quadratic minimum \(1/(u^\top H^{-1}u)\) |
| [PositiveRankOneDeterminant](../OddZetaConditional/PositiveRankOneDeterminant.lean) | `det_rankOne_shift`, `rankOne_slope_pos` | Affine determinant pencil and positive slope |
| [PositiveRationalApproximation](../OddZetaConditional/PositiveRationalApproximation.lean) | `irrational_of_positive_rational_approximations` | Final integer-lattice contradiction |
| [Zeta7EulerVariationalConstruction](../OddZetaConditional/Zeta7EulerVariationalConstruction.lean) | `ZETA7_EULER_HANKEL_VARIATIONAL` | Actual seventh-zeta variational family |
| [Zeta7EulerStructuralClosure](../OddZetaConditional/Zeta7EulerStructuralClosure.lean) | `ZETA7_IRRATIONAL_OF_ADJACENT_ADMISSION` | Existing actual \(\zeta(7)\) receiver with one arithmetic input |

The new `UniformAdjacentAdmission` module supplies proof bodies for:

1. Generic adjacent-gap estimates from positive, half-contracting errors.
2. A decidable rational finite check.
3. `ADJACENT_ADMISSION_IFF_PREVIOUS_ERROR_ADMISSION`, with the exact next
   denominator / previous error pairing.
4. `irrational_of_adjacent_admission`, reusing the existing generic receiver.
5. `ALL_ODD_ZETA_IRRATIONAL_OF_UNIFORM_ADJACENT_ADMISSION`, whose conclusion
   is the repository's actual `oddZeta k` for every \(k\ge1\).

The concrete `Zeta7UniformGramAttachment` module supplies the existing actual
positivity and half-contraction providers, rewrites the previous error using
the existing reciprocal Gram identity, and connects its Gram admission to the
existing one-input seventh-zeta receiver.

The new generic family theorem keeps all providers explicit. It does not
claim that the source already contains an all-odd implementation of the
Euler moment construction. Its second natural index is degree \(d\), so the
mathematical matrix size above is \(n=d+1\).

The root [OddZetaConditional.lean](../OddZetaConditional.lean) also already
contains `HVR_GP_AHVRPNT_ALL_ODD_ZETA_IRRATIONALITY`. Its inputs are a
specific `PhaseData`, `CircleRealization`, `JensenInput`, and
`HVRMixedPacket` for every odd index. Those refer to another selected
determinant/phase family. An Euler-tail circle construction does not
automatically provide that exact phase readout.

## 3. The exponent ladder already exists for arbitrary powers

Despite its historical filename,
[Zeta3EulerMomentBridge.lean](../OddZetaConditional/Zeta3EulerMomentBridge.lean)
proves, for all natural \(s,k\),
\[
\nu_{s+k}(E^kP)=\nu_s(P),\qquad
E=x\frac d{dx}+1,\qquad
\nu_s(x^i)=\frac1{(i+1)^s}.
\]
The exact declarations are `moment_euler` and
`moment_euler_iterate`. Taking \(k=2\) connects every consecutive pair of
odd exponents:
\[
\boxed{\nu_{s+2}(E^2P)=\nu_s(P).}
\]
This is a direct reusable source theorem, with no odd-exponent conjecture.

It transports a linear functional. It does not by itself transport a Gram
minimum, an annihilator, or its reduced denominator. In particular,
\[
E(PQ)=(EP)Q+P(EQ)-PQ,
\]
so the operator is not multiplicative and does not simply carry polynomial
squares to squares.

The newer [weighted-trial and cube-cross note](ZETA7_WEIGHTED_TRIAL_AND_CUBE_CROSS.md)
also gives the weighted operator
\[
B_J=x(1-x)\frac d{dx}+1-(J+2)x
\]
and the exact mathematical identity
\[
\nu_{s+1,J}(B_JP)=\nu_{s,J+1}(P),
\qquad \nu_{s,J}(P)=\nu_s((1-x)^JP).
\]
Its row-dependent coefficients must be retained when moving to Hankel
matrices. A moment recurrence does not establish a fixed low-rank relation
or transfer an orthogonality certificate automatically.

## 4. A genuine circle, unitary, Toeplitz, and HVR attachment

Put \(r_s(k)=E_k^{(s)}\). For any \(b>1\), let
\[
P_r(\theta)=\frac{1-r^2}{1-2r\cos\theta+r^2},\qquad
f_{s,b}(\theta)=\int_0^{1/2}P_{y/b}(\theta)\,d\mu_s(y),
\]
and define a circle measure by
\[
d\nu_{s,b}(\theta)=f_{s,b}(\theta)\frac{d\theta}{2\pi}.
\]
The absolutely convergent Poisson Fourier expansion gives
\[
\nu_{s,b}(\mathbb T)=\zeta(s),\qquad
\int e^{ik\theta}\,d\nu_{s,b}(\theta)=\frac{r_s(k)}{b^k}
\quad(k\ge0).
\]
This is an exact scalar-moment and mass-preserving lift.

On \(L^2(\mathbb T,\nu_{s,b})\), multiplication by \(e^{i\theta}\) is
unitary. With \(v=1\),
\[
\langle v,U^kv\rangle=\frac{r_s(k)}{b^k},\qquad
\|v\|^2=\zeta(s).
\]
These data match `CircleMomentWitness` and
`positivePairs_at_of_unitaryOrbit` in
[GrandRHAxiomTransport.lean](../../langlands-assembly/LanglandsAssembly/GrandRHAxiomTransport.lean).
The original multiplication operator \(M_y\) is a contraction; the lift is
what supplies the unitary required by this receiving theorem.

There is also a quantitative lower bound. Since \(0\le y/b<1/(2b)\),
\[
\zeta(s)\frac{2b-1}{2b+1}
\le f_{s,b}(\theta)
\le\zeta(s)\frac{2b+1}{2b-1}.
\]
Thus every finite Toeplitz section
\[
T_{s,b,n}
=\left[\frac{r_s(|i-j|)}{b^{|i-j|}}\right]_{0\le i,j<n}
\]
satisfies
\[
\boxed{\frac{\zeta(s)}3I\le T_{s,b,n}\le3\zeta(s)I.}
\]
Equivalently, using the uniform zeta bound,
\[
\frac13I\le T_{s,b,n}\le\frac{15}{4}I.
\]

For the source's `ToeplitzPositiveAt r_s b M`, \(M\) is the diagonal
coefficient added to the off-diagonal form. The preceding floor permits
\[
M=\frac{2\zeta(s)}{2b+1};
\]
the looser choice \(M=\zeta(s)\) also works. The lower spectral floor
\(\zeta(s)/3\) is not itself the source's required diagonal coefficient.

The geometric estimate also yields
\[
\sum_{k\ge0}\left|\frac{r_s(k)}{b^k}\right|^2
\le\frac{\zeta(s)^2}{1-(2b)^{-2}}.
\]
Hence the tail sequence satisfies the actual `WeightedL2` definition in
[GrandRHNativeCircle.lean](../../langlands-assembly/LanglandsAssembly/GrandRHNativeCircle.lean).
That file proves `positiveToeplitz_iff_weightedL2`. Finally,
[GrandRHHVRTransferCollapse.lean](../../langlands-assembly/LanglandsAssembly/GrandRHHVRTransferCollapse.lean)
proves `hvrTransfer_iff_positiveToeplitz` for every supplied
`HVRBernsteinGrowth` object, using its `variation_one` field.

These are exact receiver matches for the Euler-tail sequence. They do not
supply `AutomorphicWeightedL2 A`, whose sequence is the specified
`finitePrimeLaguerre A D`. The latter requires an identity with that actual
arithmetic sequence. The `moment_eq` field in
[GrandRHHVRPositiveMomentLift.lean](../../langlands-assembly/LanglandsAssembly/GrandRHHVRPositiveMomentLift.lean)
makes the missing identification explicit.

## 5. The precise GGH connection, including an auxiliary coercivity provider

The actual [Spine/GGH.lean](../../Spine/GGH.lean) defines
\[
\operatorname{packetScore}(L,r,h)
=\|r\|^2-\|r-Lh\|^2-\|h\|^2.
\]
For a real Hilbert space, this equals
\[
2\langle L^*r,h\rangle-\langle h,(I+L^*L)h\rangle.
\]
The shared finite-dimensional algebra is
\[
\sup_h(2\langle v,h\rangle-\langle h,Ah\rangle)
=\langle v,A^{-1}v\rangle
\]
for positive definite \(A\). The zeta minimum uses \(A=H\); the GGH score
uses \(A=I+L^*L\).

The Poisson lift gives an actual auxiliary finite-score theorem. Take
\(L_n=T_{s,b,n}^{1/2}\). Then
\[
\sup_h\operatorname{packetScore}(L_n,r,h)
=\langle r,T_{s,b,n}(I+T_{s,b,n})^{-1}r\rangle
\ge\frac{\zeta(s)}{\zeta(s)+3}\|r\|^2
\ge\frac14\|r\|^2.
\]
The standard orthonormal basis is a valid finite tangent library.

For the bounded infinite Toeplitz operator \(T\) on real \(\ell^2\), take
\(L=T^{1/2}\). The optimizer
\[
h_*=(I+L^*L)^{-1}L^*r
\]
has score at least \(\|r\|^2/4\). Since \(P_nh_*\to h_*\), continuity of
the score supplies a finite packet with score at least
\[
\boxed{\frac18\|r\|^2.}
\]
For \(r=0\), use the zero packet. Thus \(\eta=1/8\) is a uniform finite-packet
provider for this auxiliary linear graph, with the packet size allowed to
depend on the residual. This holds pointwise in \(r\), hence also along any
specified trajectory of this graph.

This is a substantive attachment to the exact form of
`CandidateOneFiniteGramPremise`. It does not supply that premise for the
native NSE graph. Doing so requires identification of the actual graph
derivative, residual, Hilbert norms, and calibrated tangent directions.
The source declaration
`GGH_CANDIDATE_1_FINITE_GRAM_COERCIVITY_CLOSURE` is a definition of a
conditional proposition at the reviewed revision, not a proof of native
closure. The [GGH endpoint register](../../endpoints/GGH_ENDPOINT.txt)
retains the native packet-coercivity provider as an open input.

### Why the Toeplitz floor does not settle the Hankel arithmetic condition

The matrices use the same moments differently:
\[
H_{ij}=E_{J+i+j},\qquad
T_{ij}=E_{|i-j|}/b^{|i-j|}.
\]
The infinite Hankel Gram operator is trace class, because
\[
\sum_{i\ge0}E_{J+2i}\le\frac43 E_J.
\]
The infinite Toeplitz operator has a positive uniform lower bound and
infinite trace. They are not unitarily equivalent.

There is nevertheless an exact relation. In the bi-infinite Toeplitz
matrix, take rows \(i\ge0\) and columns \(-J-j\), \(j\ge0\), for \(J\ge1\).
The resulting cross-block is
\[
\left[\frac{E_{J+i+j}}{b^{J+i+j}}\right]_{i,j\ge0}.
\]
For a finite section and \(D_b=\operatorname{diag}(1,b,\ldots,b^{n-1})\),
the original \(H\) is \(b^JD_b(\text{cross-block})D_b\).
Choosing rational \(b>1\), for example \(b=2\), makes this scaling rational.
The full Toeplitz coercivity bound does not give a lower floor for this
cross-block, or a bound on the rational root's reduced denominator.

More generally, rational congruence of the formal pencil,
\[
P(X)=Xuu^\top-L,\qquad
P'(X)=B^\top P(X)B,\quad B\in GL_n(\mathbb Q),
\]
preserves its root and preserves \(u^\top H^{-1}u\) when the readout is
changed to \(B^\top u\). A unimodular integral change also preserves the
coefficient lattice. Identifying only real Hilbert spaces, without the
formal rational pencil and readout, is insufficient for this transfer.

## 6. A direct attachment to the generic MMSM finite-window theorem

Use the separate arithmetic index space \(D=\{m\in\mathbb N:m\ge1\}\)
and the fixed probability law
\[
\mu_\zeta(\{m\})=2^{-m}.
\]
Every subset is measurable, and every prescribed odd index has positive
mass. Consequently
\[
\mu_\zeta(A)=1\quad\Longleftrightarrow\quad A=D.
\]

For window \(B\in\mathbb N\), a witness consists of \(m,J,n\), with
\(m,n\ge1\), and the exact rational certificate
\[
(B+1)q_{2m+1,J+1,n}\delta_{2m+1,J,n}<1.
\]
Its trace returns \(m\). Shortening to a smaller window preserves the
certificate because the gap is positive.

Assign cost \(m+J+n\), and let \(S_{B,K}\) be the represented indices with
cost at most \(K\). Including \(m\) in the cost makes these sets genuinely
finite and their membership decidable by finitely many exact rational
tests. The generic `finiteTraces_exhaust` theorem would also accept cost
\(J+n\), but that choice alone need not make the trace set finite.

The actual declarations in
[MMSM/Window.lean](../../B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/MMSM/Window.lean)
are `Windows`, `finiteTraces_exhaust`, `window_mass`, and
`coverage_of_realization`. They apply to this model as follows:

- `Windows.shorten`: monotonicity in \(B\).
- `finiteTraces_exhaust`: every existing certificate has finite cost.
- Global witnesses: a sequence choosing one finite witness for every \(B\).
- `Windows.Realizes`: countable choice gives exact equality between
  all-window admission and the global trace image.
- Soundness: the integer-gap argument in Section 1.

The remaining coverage provider is
\[
\tag{M}
\forall B,\quad\sup_K\mu_\zeta(S_{B,K})=1.
\]
It is exactly equivalent to (U).

For (M) to imply (U), if a particular \(m\) had no window-\(B\)
certificate, every \(S_{B,K}\) would omit an atom of mass \(2^{-m}\), so
its mass would be at most \(1-2^{-m}\). Conversely, given (U), choose
certificates for a finite prefix \(m=1,\ldots,M\). Their maximum cost
gives a finite set with mass at least \(1-2^{-M}\).

Thus the same uniform arithmetic obligation can be stated as a finite
certificate mass-exhaustion theorem and passed through an existing generic
assembly. There is no additional PDE-style global compatibility problem in
this chosen arithmetic witness model.

The canonical Gaussian MMSM theorem cannot replace (M): a Gaussian null
exceptional set can contain every member of a prescribed countable family.
The positive-atomic law is what turns full mass into pointwise coverage of
all odd indices here.

## 7. Exact finite prime-Laguerre attachments

The minimizer coefficient vector is rational, even though its Gram matrix
contains \(\zeta(s)\). One direct proof uses the rational bordered system
\[
\begin{pmatrix}L&-u\\u^\top&0\end{pmatrix}
\binom a\rho=\binom01.
\]
If a homogeneous pair \((d,\eta)\) satisfies \(Ld=\eta u\), \(u^\top d=0\),
then
\[
d^\top Hd=-d^\top Ld=0.
\]
Positive definiteness forces \(d=0\), then \(\eta=0\). The bordered matrix
is invertible over \(\mathbb Q\); its unique solution is rational.
The equations yield
\[
Ha=(\zeta(s)-\rho)u,\qquad
\rho=a^\top La.
\]
This is the same normalized minimizer and determinant root.

Expanding the literal Euler sums therefore gives
\[
\rho_{s,J,n}=\sum_{\ell=1}^{N}\frac{A_\ell}{\ell^s},
\qquad N=J+2n-2,\quad A_\ell\in\mathbb Q.
\]
The coefficients can be generated without knowing \(\zeta(s)\).
More explicitly, with \(a_i\) the minimizer coefficients, put
\[
C_{K,\ell}
=c_s(-1)^{\ell-1}
\sum_{j=\ell-1}^{K-1}\binom j{\ell-1}2^{-j-1}
\]
for \(1\le\ell\le K\), and zero otherwise. Then
\[
A_\ell=\sum_{i,j}a_i a_j C_{J+i+j,\ell}.
\]

Using the finite identity
\(\sum_{d\mid\ell}\Lambda(d)=\log\ell\), for \(N\ge2\) obtain
\[
\rho_{s,J,n}-A_1
=\sum_{d=2}^{N}\frac{\Lambda(d)}{d^3}\widetilde W_s(d),
\]
where
\[
\widetilde W_s(d)
=\frac{d^3}{d^s}
 \sum_{a=1}^{\lfloor N/d\rfloor}
 \frac{A_{da}}{a^s\log(da)}.
\]
Interpolate these \(N-1\) real values at the distinct nodes \(5\log d\)
in the \(\operatorname{laguerreOne}_j\) polynomial basis. There are real
coefficients \(\lambda_0,\ldots,\lambda_{N-2}\) with
\[
(\rho_{s,J,n}-A_1:\mathbb C)
=\sum_{j=0}^{N-2}(\lambda_j:\mathbb C)
 \operatorname{dirichletLaguerreWindow}(\chi_0,j,N),
\]
where \(\chi_0\) is the principal character at conductor one.
The source's literal window retains exponent \(3\): all dependence on \(s\)
is in the finite weights. There is no extra factor \(5\) in this identity.

The cases \(N=0\) and \(N=1\) have respectively \(\rho=0\) and
\(\rho=A_1\), so the prime sum is empty. For the adjacent gap, use the
common cutoff \(J+2n-1\) and pad the previous coefficient vector by zeros.

This matches the finite windows in
[AHVRPNTHVRDirichletLaguerreBridge.lean](../../langlands-assembly/LanglandsAssembly/AHVRPNTHVRDirichletLaguerreBridge.lean).
Its exact automorphic identity is
\[
\operatorname{finitePrimeLaguerre}(A,D,j)
=\operatorname{poleTaylorCoefficient}(A,D,j)
-5\,\operatorname{dirichletLaguerreWindow}
 (\chi,j,\operatorname{primeCutoff}(j)),
\]
after a supplied `DirichletLaguerreSpecialization`.
The factor \(5\), pole term, and selected cutoff belong to this latter
identity and cannot be dropped.

This extends the finite readout method in
[ZETA3_AHVR_HVR_GP_ARITHMETIC_CROSS_INFERENCE.md](ZETA3_AHVR_HVR_GP_ARITHMETIC_CROSS_INFERENCE.md).
It does not yet control:

- the amplification \(\sum_j|\lambda_j|\);
- the varying cutoff \(N\) versus \(\operatorname{primeCutoff}(j)\);
- arithmetic heights after logarithmic interpolation;
- reduced denominator cancellation;
- estimates uniform over these changing tests.

These are substantive arithmetic/quantitative obligations; a fixed-test
AHVR estimate alone does not provide them.

## 8. Where AHVR and LCM estimates really enter

[Zeta3Native/LCMArithmetic.lean](../OddZetaConditional/Zeta3Native/LCMArithmetic.lean)
already proves `lcmUpto_pow_le_pow_of_psi_budget` for every natural power
\(k\), not just \(k=3\). It uses the actual identity
\[
\log D_N=\psi(N),\qquad D_N=\operatorname{lcm}(1,\ldots,N).
\]
Given \(\psi(N)\le cN\) and \(kc\le\log A\), it yields \(D_N^k\le A^N\).

[Zeta3Native/AHVRLiteralBridge.lean](../OddZetaConditional/Zeta3Native/AHVRLiteralBridge.lean)
identifies the modulus-one raw character error with the literal
\(\psi(x)-x\), then passes a supplied raw estimate to the principal
square-root envelope. It does not identify this input with every differently
named sharp AHVRPNT, zero-statistic, or GRH endpoint.

These results control explicit denominator-clearing factors. The reduced
denominator also depends on integer content. If an integer scaling of the
advanced affine pencil is
\[
A_{s,J+1,n}X-B_{s,J+1,n},
\]
then
\[
q_{s,J+1,n}
=\frac{|A_{s,J+1,n}|}
 {\gcd(|A_{s,J+1,n}|,|B_{s,J+1,n}|)}.
\]
Thus (G) is exactly the demand that, for each odd \(s\),
\[
\sup_{J,n}
\frac{\mathcal K_{s,J,n}\,
 \gcd(|A_{s,J+1,n}|,|B_{s,J+1,n}|)}
 {|A_{s,J+1,n}|}
=+\infty.
\]
A common scaling of \(A,B\) cancels from this expression. This formulation
isolates the useful missing attachment: an integer-content estimate that
keeps the reduced denominator small enough relative to the inverse Gram gain.
The inspected AHVR, Toeplitz, and GGH receiver types do not contain this
comparison.

## 9. Boundaries of the other named donors

The donor files
[ATierHXY](../OddZetaConditional/Donors/ATierHXY.lean) and
[ATierCayley](../OddZetaConditional/Donors/ATierCayley.lean)
declare opaque predicates and external theorem roots as axioms.
Their derived RH equivalences concern those specific predicates.
Constructing a positive Gram operator, Schur function, or unitary orbit
does not identify the new object with those predicates.

[NativeEndpoints.lean](../OddZetaConditional/Donors/NativeEndpoints.lean)
has a more concrete `HVRPositiveResolvent` record. The normalized measure
\(\mu_s/\zeta(s)\) supplies its probability and moment part, and
\[
R_s(z)=\int\frac1{1-zy}\frac{d\mu_s(y)}{\zeta(s)}
\]
has a genuine positive-imaginary-part resolvent realization on the upper
half-plane. Identifying it with the record's specified
`actualLogDerivative`, and then the registered historical endpoint,
remains a separate exact identity.

The TPC theorems
`TPC_IFF_GGH_TAIL_SATURATION` and `TPC_IFF_GP_TAIL_FLOOR` in
[ArithmeticCore.lean](../../attack-on-TPC/AttackOnTPC/ArithmeticCore.lean)
use a diagonal already defined from the twin-prime predicate. They are
not generic positive-operator transfer theorems.
[AttackOnTPC.lean](../../attack-on-TPC/AttackOnTPC.lean) does provide useful
exact-readout/error/margin architecture, including
`LOGARITHMIC_FINITE_DUAL_INVERSION`, but retains a cofinal arithmetic
margin provider. For zeta the matching margin is the rational number
\(1-Bq\delta\); its positivity still has to be proved.

A simple rational counterexample demonstrates why these boundaries matter.
Take \(d\mu=2\,dy\) on \((0,1/2)\). Its mass is \(1\), and
\[
E_J=\frac1{(J+1)2^J},\qquad L_J=1-E_J
\]
are rational. It has the same positive Hankel construction, contraction,
Poisson lift, Toeplitz coercivity, and auxiliary GGH packet-score bounds.
Nevertheless its target is rational. For every advanced root \(p/q<1\),
\[
q(1-p/q)\ge1,\qquad q\delta\ge1.
\]
The arithmetic provider fails exactly where it should.

## 10. Present attachment status

| Attachment | Status at this work boundary |
|---|---|
| Generic quadratic minimum and rank-one determinant | Existing source proof bodies located |
| Actual seventh-zeta one-arithmetic-input receiver | Existing source declaration located |
| Generic adjacent / previous-error equivalence and all-odd receiver | New opt-in proof bodies prepared; native check unobserved |
| Actual seventh-zeta Gram-admission specialization | New opt-in proof bodies prepared; native check unobserved |
| All-odd Euler moment / Poisson / Toeplitz / auxiliary GGH construction | Mathematical derivation recorded here; complete all-odd Lean adapter not claimed |
| Generic MMSM atomic certificate model | Exact mathematical instantiation recorded; coverage provider equivalent to (U) |
| Euler exponent ladder and arbitrary-power LCM receiver | Existing generic source declarations located |
| Exact finite prime-Laguerre readout | Mathematical adapter recorded; changing-test/height estimates open |
| Uniform reduced-denominator / integer-content comparison | Open arithmetic provider |
| Native NSE GGH or canonical Gaussian MMSM from odd-zeta data | No such implication established |

The productive next arithmetic target is (G), or its integer-content form
in Section 8. The analytic moment, circle, and auxiliary packet-score
attachments explain the GGH resemblance precisely while keeping the
remaining denominator theorem explicit.

