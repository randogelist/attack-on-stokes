# GOLDBACH_AHVR_SPECTRAL_READOUT — B-Tier

Baseline: e903bf310649e288eab659880ad8bc72fc75de0b. This advances the unified Gram certificate without
altering the local Goldbach objective or the frozen MMSM/GGH project goal.
It is an on-paper quantitative transfer and an open spectral positivity
target, not a proof of RH or Goldbach.

## 1. Literal AHVR spectral measure and log-frequency isolation

Use conductor one, chi=1, from
langlands-assembly/LanglandsAssembly/AHVRPNTSharpCutoffClosure.lean.
Its completion is entireRiemannXi. The pinned Mathlib identities
riemannZeta_eq_completedRiemannZeta₀ and
DirichletCharacter.LFunction_modOne_eq identify the completed xi
normalization and open-strip zeta zeros: multiplying
completedRiemannZeta₀(s)-1/s-1/(1-s) by s(s-1)/2 adds 1/2.
At critical-line points the Gamma and other nonzero factors preserve
analytic multiplicity.

Let Z0(h) denote the sum of h(gamma) over the actual critical-line
ordinates with those multiplicities. This is exactly the zero measure
used by the existing AHVRPNT compact-test endpoint, not the full complex
zero measure unless RH holds.

Choose the smooth even bump phi(x)=exp(1-1/(1-x^2)) for |x|<1 and 0
otherwise. Set delta_n=1/(4n), n>=2, and

    g_n(u)=phi((u-log n)/delta_n)+phi((u+log n)/delta_n).
    h_n(z)=integral_R g_n(u) exp(i*z*u) du.

The intervals about the positive log frequencies are disjoint from all
other integer log frequencies: log(n+1)-log(n)>=1/(n+1)>delta_n,
and log(n)-log(n-1)>=1/n for n>=2. Their negative reflections are
separated from the positive frequencies and from zero. Hence
g_n(log m)=1_{m=n}, g_n(0)=0. The transform is even entire and real
on the real line. Repeated integration by parts gives rapid decay
on every fixed horizontal strip for each fixed n.

Use the classical Guinand--Weil explicit formula with the convention
hhat(y)=integral_R h(t) exp(-2*pi*i*t*y)dt. Fourier inversion gives
hhat_n(y)=2*pi*g_n(2*pi*y). The full zero sum in that formula is over
h_n((rho-1/2)/i) and includes multiplicities. Under literal RH all
these arguments are real, so the sum is Z0(h_n). The formula becomes

    Z0(h_n) = A_n - 2*Lambda(n)/sqrt(n),
    A_n = 2*h_n(i/2)
          + (1/(2*pi))*integral_R h_n(t)*Re psi(1/4+i*t/2)dt.

The log(pi) term vanishes since hhat_n(0)=0. By evenness
h_n(i/2)=integral_R g_n(u)cosh(u/2)du. The gamma correction is
absolutely convergent by rapid decay and the standard digamma bound.

Reference for the normalization and hypotheses of the explicit formula:
"Bounding the log-derivative of the zeta-function", Proposition 5,
https://doi.org/10.1007/s00209-021-02820-9 .

Write w(n)=0 if n=a^k for integers a,k>=2, and 1 otherwise.
This removes precisely the proper prime powers from von Mangoldt;
Lambda already vanishes at integers that are not prime powers.
Consequently under RH,

    v(n)=1_{n prime} log(n)
        = w(n)*sqrt(n)/2*(A_n-Z0(h_n)), n>=2.

This identity uses the classical explicit formula as a proved
mathematical input. It is not a consequence of merely weak convergence
of finite AHVRPNT sums and does not presume RH outside the implication.

## 2. Finite-height compact-test readout and quantitative tail

For T>0 use chi_T(t)=max(0,min(1,2-|t|/T)), supported in [-2T,2T]
and identically one in [-T,T]. Define v_T(n) by replacing Z0(h_n)
with Z0(chi_T*h_n). Set v_T(0)=v_T(1)=0.

For each fixed n,T this is a genuine real compactly supported
continuous test, so the project's standing AHVRPNT hypothesis identifies
Z0(chi_T*h_n) as the X->infinity limit of the actual conductor-one
primeStatistic at that fixed test. Only this ordered limit is used.
There is no assertion of a diagonal X=N cutoff or uniform AHVRPNT
convergence in n,T. AHVRPNT is an optional representation of the
actual critical-line zero statistic; explicit-formula transport uses
the zero statistic directly.

On the real line, h_n(t)=2*delta_n*cos(t log n)*phiHat(delta_n*t),
where phiHat is the angular transform of phi. For every integer A>1,

    |h_n(t)| <= C_A/n*(1+|t|/n)^(-A).

The standard Riemann--von Mangoldt counting bound, with multiplicity,
is # {rho: |Im rho|<=R}=O(R log(2+R)). The same bound holds for the
critical-line subset without RH. Dyadic summation for T>=n>=2 gives

    sum_{|gamma|>T} |h_n(gamma)|
       <= C_A*n^(A-1)*T^(1-A)*log(2+T).

Indeed sum over 2^j T<|gamma|<=2^(j+1)T, use the upper bound on the
number of zeros up to 2^(j+1)T and sum
2^(-j(A-1))*(log(2+T)+j). The compact cutoff error is at most that tail.
Multiplying by sqrt(n)/2 and using |w(n)|<=1 gives under RH

    |v_T(n)-v(n)| <= C_A*sqrt(n)*(n/T)^(A-1)*log(2+T).

Consequently for n=2,...,N-1 and T>=N,

    ||v_T-v||_2 <= C_A*N*(N/T)^(A-1)*log(2+T).

For every fixed kappa>0 take T_N=N^(1+kappa). For every M>0 choose
A with kappa*(A-1)>M+1; increasing A to absorb log N gives
||v_(T_N)-v||_2=O_(kappa,M)(N^(-M)). The implicit constant depends on
kappa and M, not N. This is a zero-height truncation bound, not a
computational complexity claim or a rate for the AHVR X-limit.

## 3. Exact norm-one minor-arc kernel

Use the identical quarter-scale minor arcs m_N defined in
QuarterScaleArithmetic. For k,l in {2,...,N-1} put

    K_N(k,l)=integral_(m_N) cos(2*pi*(k+l-N)*alpha) d alpha.

This symmetric real matrix depends on N and arc geometry, not on prime
values. Indeed with ell=k+l-N and Q=floor(N^(1/4)) it is explicitly

    K_N(k,l)=1_{ell=0}
             - sum_(q<=Q) c_q(ell)*J(ell,Q/(q*N)),
    J(0,b)=2*b, J(ell,b)=sin(2*pi*ell*b)/(pi*ell) for ell!=0.

This follows from disjoint denominator-adapted major arcs on the torus,
the integral of a cosine centered at a/q and the real Ramanujan sum.
The identity is not needed to prove the norm bound.

For real x,y put S_x(alpha)=sum_k x_k exp(2*pi*i*k*alpha).
Then x^T K_N y=Re integral_(m_N) S_x S_y exp(-2*pi*i*N*alpha).
Cauchy--Schwarz, restriction to the subset m_N, and full-period finite
Parseval give |x^T K_N y|<=||x||_2 ||y||_2, hence ||K_N||op<=1.
The actual minor term is I_N=v^T K_N v. Define the spectral readout

    Htilde_N=N*S(N)+v_(T_N)^T K_N v_(T_N).

The norm bound gives

    |Htilde_N-H_N| <= (2||v||_2+||v_(T_N)-v||_2)
                      *||v_(T_N)-v||_2.

Since ||v||_2<=sqrt(N) log N, for each fixed kappa>0 and every M>0,

    Htilde_N-H_N=O_(kappa,M)(N^(-M)) under RH.

The preceding canonical covered-family RH implies literal primitive
Dirichlet GRH and hence RH at conductor one. This proves the B-Tier
analytic transfer from covered RH to the quarter-scale error bound
QuarterScaleError predictedTotal spectralPredictedTotal. It uses no
signed minor-arc positivity assumption.

## 4. Single explicit spectral construction

Let Uhat be the canonical coverage extension, z a tagged actual zero
or the extra sentinel, and d(z)=(Re rho-1/2)^2 or 0 at the sentinel.
For any fixed kappa>0 ask for eta,c>0 and X such that, for every even
N>=max(4,X) and every probe z,

    Htilde_N - c*N^(3/4+eta) - N*(1+|Htilde_N|)*d(z) >= 0.

Name: GOLDBACH_AHVR_SPECTRAL_CERTIFICATE. Equivalently construct a
single real square-root witness for this slack throughout the tail.
All scalar quantities Htilde_N use only critical-line spectral samples
at height <=2T_N, explicit archimedean/polar corrections, the integer
proper-power mask, singular series and known arc geometry. The universal
zero probes are separate from that finite sample: the certificate still
quantifies all actual tagged zeros of the covered family.

The normalized positive penalty first gives N*d(z)<1 for all even
N in the tail. This forces covered RH, before applying the conditional
readout transfer. At the sentinel Htilde_N>=c*N^(3/4+eta).
The superpolynomial error then gives H_N>=c/2*N^(3/4+eta) eventually.
Hence the original unified Gram certificate follows. Conversely, the
original certificate yields covered RH and the H_N margin. The same
error estimate transfers the margin to Htilde_N, possibly with smaller
c and larger threshold; all zero defects vanish. Thus this spectral
condition is equivalent to the original unified spectral certificate,
and not just a sufficient condition.

Through the existing two B-Tier analytic adapters the condition implies
EventualStrongGoldbach. No finite-base overlap is needed. It has not
been established, and a direct HVR/AHVRPNT proof of the signed
spectral inequality remains the substantive task. A square root chosen
after asserting positivity is not an independent construction.

## 5. Formalization boundary

AHVRSpectralReadout.lean defines the actual spectral tests and proxy
from the existing literal conductor-one multiplicities, with totalized
integrals/tsums. The B-Tier analytic well-definedness, exact explicit
formula readout, truncation and operator norm argument still need a
native formal proof. They are represented by the explicit provider
AHVRReadoutTransfer kappa, which is an argument, not an axiom declaration.
The conditional receiving source reuses the already prepared unified
certificate and the epsilon dominance theorem. Its final endpoint takes
the existing Fourier split and major-arc adapters as arguments.
No new axiom or proof of the open certificate is claimed.

Prepared source only; neither this nor the previous unified source
has matching native evidence here. No compile request, local Lean/Lake
execution, kernel audit, monitoring, CI polling or pin change.
