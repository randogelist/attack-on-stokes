# O2 — exact parabolic critical shell supply

Scope: actual native periodic mean-zero LH trajectories, d>=5 and
nu>0. The mathematical estimates below use the original weak path,
not a new mild solution constructed from it. They are on-paper
results. Universal high-shell amplitude depletion is still open;
no native compilation or final certification is asserted.

## 1. Physical modal Duhamel formula

Let z_k(t)=torusFourier(d,u(t),k), rho_k=2*pi*|k|,
f_k(t)=convForce(d,u(t),k), P_k the native Leray projection.
The native modal primitive and its a.e. derivative give, at every
0<=s<=t,

  z_k(t)=exp(-nu*rho_k^2*(t-s))*z_k(s)
      + int_s^t exp(-nu*rho_k^2*(t-r))*P_k f_k(r) dr.

For each fixed k the primitive is absolutely continuous on compact
slabs and f_k is genuinely integrable. Multiply the primitive by
exp(nu*rho_k^2*t), use its absolutely continuous product rule,
and integrate. The identity is at the original physical endpoints,
including times that are not good energy restart times. No
continuity in a stronger Sobolev space is needed.

## 2. Critical shell sequence

Set lambda_n=2^n, sigma=(d-2)/2, q=d-4, and define

  S_n={k:lambda_n<=rho_k<2 lambda_n},
  A_n(k,t)=1_(S_n)(k)*|z_k(t)|,
  U_n(t)=(sum_(k in S_n)|z_k(t)|^2)^(1/2),
  b_n(t)=lambda_n^sigma U_n(t),   b_(-1)=0.

The mean-zero property excludes the zero mode. The full kinetic
Parseval identity says sum U_n^2=||u||_2^2. The lattice count
#S_n <= (5 lambda_n)^d yields

  ||A_n||_1 <= c_d lambda_n b_n,   c_d=5^(d/2).

The finite shell amplitudes b_n are continuous in time. No finite
supremum over n is assumed.

## 3. Exact geometric separation of the forcing

For each output n, split the two input shell indices into the cases
i<=m-2 (separated) and m-1<=i<=m (comparable), with m the larger.
Overcount the two possible input orderings by a factor two.
If i<=m-2, the triad relation implies

  lambda_m/2 < rho_k < 4 lambda_m,

so |m-n|<=1. If i=m or m-1, the output radius is <4 lambda_m,
so m>=max(0,n-1).

The genuine physical convolution HasSum gives
|f_k|<=rho_k sum_j |z_j| |z_(k-j)| at each output k.
Projection is a contraction. Restricting to S_n and applying
the triangle inequality for the finite output l2 norm gives:

Separated inputs:
  ||1_(S_n)(A_i*A_m)||_2 <= ||A_i||_1 U_m
                            <= c_d lambda_i b_i U_m.

Comparable inputs:
  ||1_(S_n)(A_i*A_m)||_2 <= (#S_n)^(1/2) U_i U_m
                            <= c_d lambda_n^(d/2) U_i U_m.

The first line is the finite convolution l1-l2 estimate; the
second is Cauchy-Schwarz for each fixed output. For comparable
inputs i=m or m-1, U_i<=2^sigma lambda_m^(-sigma)b_i.

Define the nonnegative functions

  P_n(t)=sum_(m>=0, |m-n|<=1) b_m(t)
                   * sum_(0<=i<=m-2) 2^(i-n) b_i(t),

  H_n(t)=sum_(m>=max(0,n-1)) 2^(-(d-2)*(m-n))
                   * b_m(t)*(b_m(t)+b_(m-1)(t)).

Empty sums vanish. The exponents in these formulae are real
integer differences, not truncated natural subtraction.

The forcing estimate is

  lambda_n^sigma ||(P_k f_k(t))_(k in S_n)||_2
     <= C_d lambda_n^2 (P_n(t)+H_n(t)),                (1)

with C_d=4*c_d*2^sigma. Indeed the output derivative costs at
most 2 lambda_n, and the overcounting costs two. In the first
case lambda_n^sigma/lambda_m^sigma<=2^sigma; in the second
sigma+1+d/2=d and 2sigma=d-2. The stated constants need not
be sharp.

All operations are legitimate on the original energy slice.
P_n is a finite sum. H_n is finite for every n and every time:
its diagonal part equals lambda_n^(d-2) sum U_m^2 on the indicated
tail, and its off-diagonal part equals 2^(-sigma) lambda_n^(d-2)
sum U_m U_(m-1) (with the missing negative index omitted).
Cauchy-Schwarz and Parseval control these sums by the kinetic energy.
Countable nonnegative sums of the continuous modal amplitudes
are measurable. For a fixed output n, both functions are bounded
on a compact time slab by constants depending on n and ||a||_2.
No summability of the full critical sequence is inserted into (1).

## 4. Dynamic shell inequality

Take the finite-dimensional l2 norm of the modal Duhamel formula.
The diagonal heat operator on S_n has norm at most
exp(-nu lambda_n^2*(t-r)). By the Bochner triangle inequality and
(1), for every 0<=s<=t,

  b_n(t) <= exp(-nu lambda_n^2*(t-s))*b_n(s)
      + C_d lambda_n^2 int_s^t
          exp(-nu lambda_n^2*(t-r)) (P_n(r)+H_n(r)) dr.   (2)

This is a nonlocal dyadic Volterra inequality on the actual native
trajectory. It does not assert an evolution equation for sup_n b_n
when that supremum is infinite.

For a fixed late unit window [S,S+1], S>=1, use s=S-1. The heat
contribution has the uniform bound

  sup_(n>=0,t in [S,S+1])
      exp(-nu lambda_n^2*(t-S+1))*b_n(S-1)
   <= A_(d,nu) ||u(S-1)||_2,

where A_(d,nu)=sup_(x>=1) x^sigma exp(-nu*x^2)<infinity.
The on-paper exponential kinetic estimate gives
||u(S-1)||_2 <= ||a||_2 exp(-nu*(S-1)). Thus the inherited
linear component becomes arbitrarily small at every frequency,
uniformly over the path family. No moving finite cutoff is needed
for that component.

## 5. Parabolic nonlinear supply criterion

For fixed N>=0, define the nonnegative actual supply

  R_n(S,t,u)=lambda_n^2 int_(S-1)^t
         exp(-nu lambda_n^2*(t-r)) (P_n(r)+H_n(r)) dr.

Let C_q=384*4^q be the all-high absorption constant from
O2_HIGH_SHELL_AMPLITUDE_ABSORPTION.md, and define
b_* = nu/(2*C_q*c_d).

Sufficient extra property, named ParabolicShellSupplyDepletion:

  For every admissible a and every S0>=1 there is a finite
  H>=S0+1 such that every native path with datum a has a unit
  window [S,S+1] inside [S0,H] on which, for almost every t,

      for every n>=N, R_n(S,t,u) <= b_*/(2*C_d).

Take S0 sufficiently late that the inherited heat contribution
in section 4 is <=b_*/2. By (2), b_n(t)<=b_* on the selected
window for all n>=N on a common full-measure set. Hence

  B_N(u(t))=sup_(n>=N) lambda_n^(-1)||A_n||_1
                 <= c_d b_* = nu/(2*C_q).

The all-high cap bound yields |highCapWork|<=nu D_R/2.
At late times the existing fixed-band mixed estimate absorbs the
other terms. The existing conditional capped admission receiver
then gives the exact O2 target for every D>0.

This is a sufficient nonlinear supply criterion, not a proof of
it or an assertion that it is logically weaker than HilbertAdmission.

## 6. Exact obstruction: nonlinear resupply, not the initial heat tail

For any n>=N and t in [S,S+1], if b_n(t)>b_* after the inherited
heat contribution is <=b_*/2, (2) forces

  R_n(S,t,u)>b_*/(2*C_d).

This gives a quantitative necessary nonlinear resupply at every
such excessive shell observation. It is an inequality at a specified
shell and time, not an assertion that a particular shell stays
occupied or that a limiting singularity exists.

Ordinary energy control bounds H_n by a constant times
lambda_n^(d-2) ||u||_2^2. At a good gradient time it also bounds
H_n by a constant times lambda_n^(d-4)||grad u||_2^2,
using that the comparable input indices are at least n-2.
Neither estimate gives a bound uniform in n when d>=5.
Integrating the second with the heat kernel does not create the
missing frequency power from mere L1 time integrability of the
dissipation. Exponential depletion of kinetic energy in time
does not justify taking a supremum over infinitely many shell indices.

The remaining analysis must prove a uniform estimate on the
actual nonlinear supply, or use its signed cancellations beyond
these nonnegative convolution majorants. No unconditional
higher-dimensional O2 closure follows from the dynamic inequality.

The fixed-mode Duhamel identity is separately suitable for native
Lean formalization using the existing modal primitive. The dyadic
convolution, heat-norm estimate and full all-high absorption
remain on-paper bridges until formalized and checked.
