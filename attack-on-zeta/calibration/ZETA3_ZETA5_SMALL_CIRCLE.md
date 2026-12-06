# Zeta(3) and zeta(5): finite-type calibration of the mixed HVR circle

Status: B-Tier on-paper conditional derivation under RH/Dirichlet GRH and
the existing determinant phase provider. No new Lean work pass.
Reference receiver: attack-on-zeta/OddZetaConditional.lean at
2ee776e74c45f7ac65e15591e3def12dedebbdbd (native work pass).
Reference soft layer: 1908b875c12cb71d09841808eb4469c3db17596d.
This is a new radius-parameterized calibration, NOT a proof of O4 for the
existing fixed radius 1/4. The compiled receiver is unchanged.

## 1. Common phase and arithmetic inputs

Let k>=1, x=zeta(2k+1), n_m=2^m, h_m=floor(sqrt(m))!,
and let p=p_m be the controlled prime modulus in PhaseData k:
2^(4km)<p<2*2^(4km). Let alpha_m=a_m/p_m, with p not dividing a_m.
Use the PhaseData estimate |alpha_m-h_m x|<=p^(-1+o(1)).
Stirling's bound gives log(h_m)=O(sqrt(m)*log(m+2))=o(log p).

For the calibration only, assume a finite irrationality-type bound
  |x-b/q| >= c q^(-M)       (b integer, q>=1),
where c>0 and M>=2. A published irrationality exponent strictly less
than M implies this version, including nonreduced fractions (reduce
the fraction, and absorb finitely many small denominators into c).
It already implies irrationality. It is an independent benchmark input,
not an admissible way to prove irrationality of zeta(7) without a
separate arithmetic argument.

Use M=6 for zeta(3), from Rhin--Viola's bound below 6, and M=88 for
zeta(5), based on Litsey's reported November 2026 exponent <=87.
These are conservative benchmark choices, not claims of new records
or a local verification of those external proofs.

References:
- https://www.math.ru.nl/~zudilin/zw/Rhin-Viola_AA_2001.pdf
- https://hexagonmath.org/2611.00841v1
- https://github.com/mo271/Zeta5 (the separate weight-five irrationality
  formalization; different Lean foundation, not imported here).
- https://encyclopediaofmath.org/wiki/Vaughan_identity (prime exponential
  sum estimate).
- https://openmaths.org/courses/NT-DIRL/NT-DIRL-08.html (uniform GRH
  character prime-sum estimate).

## 2. Diophantine-to-minor-arc bridge

The finite-type bound implies
  |h_m x-b/q| >= c h_m^(1-M) q^(-M).
For every real X with 2<=X<=p^2, Dirichlet approximation applied to
alpha_m with Q=floor(sqrt X) gives a reduced b/q with
  1<=q<=Q, |alpha_m-b/q|<=1/(q Q)<=1/q^2.
Consequently
  c h_m^(1-M) q^(-M)
    <= p^(-1+o(1)) + 2/(q sqrt X).
At least one term on the right is at least half the left side.
If it is the first term, q>=p^(1/M-o(1))>=p^(-o(1))X^(1/(2M)).
If it is the second, q>=C h_m^(-1)X^(1/(2(M-1)))
>=p^(-o(1))X^(1/(2M)).
The o(1) loss is uniform in X over this interval, since it is controlled
by h_m, c, M and the uniform PhaseData error at the given m.

Vaughan's classical inequality now yields
  |S_m(X)| <= C (X/sqrt q + X^(4/5) + sqrt(Xq)) log^4(2X)
            <= p^o(1) X^(1-1/(4M)) log^4(2X),
where S_m(X)=sum_(ell<=X) Lambda(ell)e(alpha_m ell).
The inequality uses q<=sqrt X and M>=2.

## 3. Uniform GRH tail and small-circle upper estimate

Write c_m=-1/(p_m-1), P_m(X)=S_m(X)-c_m X.
At prime modulus the Gauss-character decomposition, the uniform GRH
bound psi(X,chi)-1_(chi=chi0)X=O(sqrt X log^2(pX)), and the bad-prime
power correction give
  |P_m(X)| <= C sqrt(p) sqrt(X) log^2(2pX).
The sum of absolute Gauss coefficients is O(sqrt p). The prime p powers
contribute O(log X), absorbed by the same estimate.
The constant is uniform in p, a and X>=2.

The actual regularized readout of the existing receiver is
  R_m(s)=sum_(ell>=1) Lambda(ell)e(alpha_m ell)ell^(-s)-c_m/(s-1).
Partial summation first on Re(s)>1 gives
  R_m(s)=c_m+s integral_1^infty P_m(X) X^(-s-1)dX.
The uniform GRH bound makes the integral analytic on Re(s)>1/2,
so uniqueness identifies it with CircleRealization on their common disk.

Let 0<rho<1/(4M) and restrict to |s-1|<=rho.
Split the integral at p^2. The portion up to p^2 is bounded by
  p^o(1) integral_2^(p^2) X^(rho-1/(4M)-1)log^4(2X)dX
    + O(p^(-1+2rho)).
The interval [1,2] contributes O(1). Since rho<1/(4M), the first
integral is bounded by a constant depending only on the fixed M,rho.
The tail beyond p^2 is
  O(p^(-1/2+2rho) log^2(2p)),
which tends to zero since rho<1/4.
Thus sup_(|s-1|<=rho)|R_m(s)|<=p^o(1), and the actual normalized
circle energy E_m(rho) satisfies
  lim_m log(1+sqrt(E_m(rho)))/m=0.

For the bare scalar packet contract, the cells F(m,0)=sqrt(E_m(rho))
embedded in C and F(m,j)=0 for j>0 realize the norm readout and have
epsilon-exponential growth for every epsilon>0. This is a new explicit
packet for the mathematical contract, not an identification with the
original historical HVR construction.

## 4. General radius Jensen obstruction

If x is rational, the factorial clearing makes h_m x integral for all
large m. Then alpha_m is within p^(-1+o(1)) of an integer.
On the disk define the holomorphic defect
  D_m(s)=(s-1)(R_m(s)+zeta'(s)/zeta(s)),
continued at s=1 by D_m(1)=-1.
On compact subarcs of the open right semicircle, absolute convergence
and |e(u)-1|<=min(2,2*pi*|u|) give
  log|D_m(1+rho e^(i theta))|
    <= -rho*cos(theta)*log p+o(log p).
The regularization term is O(1/p). The squared circle norm of D_m is
O_rho(1+E_m(rho)), using the bounded pole-removed zeta logarithmic
derivative on the disk under RH.

Jensen gives mean log|D_m|>=0. For the complement of a compact
right semicircle subarc of normalized length l, log concavity bounds
the log integral above by (l/2)log(C(1+E_m)/l).
Exhausting the right semicircle, its normalized cosine integral is
1/pi and the complement length tends to 1/2. Hence
  liminf_m log(1+E_m(rho))/log p_m >= 4rho/pi,
or, for the packet norm,
  liminf_m log(1+sqrt(E_m(rho)))/m >= 8 k rho log(2)/pi.
This is the positive lower obstruction for any fixed 0<rho<1/2
where the analytic realization is available. It reduces at rho=1/4
to the existing receiver's rate.

## 5. Calibration results and remaining noncircular target

zeta(3): M=6; take rho=1/32 (<1/24).
zeta(5): M=88; take rho=1/400 (<1/352).
A common radius 1/400 works for both. In each benchmark the finite
irrationality measure plus GRH proves subexponential circle norm growth.
The original radius 1/4 has NOT been calibrated by this estimate.

Proposed endpoint: ODD_ZETA_FINITE_TYPE_SMALL_CIRCLE_HVR_CALIBRATION.

For zeta(7), a finite irrationality exponent is not available and
assuming one would already assume more than irrationality. Instead
seek the following determinant-phase-specific minor-arc admission
along a cofinal subsequence:
  exists fixed 0<delta<1/5 such that, for every eps>0, eventually
  for all 2<=X<=p_m^2 there exists a reduced b/q satisfying
  p_m^(-eps) X^(2delta)<=q<=sqrt X,
  |alpha_m-b/q|<=1/q^2.
For feasibility one can restrict delta<=1/4. Vaughan gives
|S_m(X)|<=p^o(1) X^(1-delta)log^4(2X); the same GRH tail gives
subexponential energy on any fixed 0<rho<min(delta,1/4).
This is a sufficient arithmetic input on the actual phase, not a
consequence yet derived from AHVRPNT or from principal HVR.
It also cannot hold for rational x, by the Jensen obstruction.
The next research task is to derive it (or the weaker integrated
energy bound) from the project's arithmetic machinery independently
of an irrationality measure for zeta(7).

The calibration only recovers a known conclusion under extra
groundwork. It does not promote O4 at radius 1/4, the soft axiom
layer, or any zeta(7) theorem. No native compilation or new compiler
request, no goal/pin change, no explicit hashing or kernel audit.
