# O2 — dyadic signed injection and the exact missing moment

Status: on-paper reduction, not a proof of universal periodic admission.
Keep the existing native capped admission receiver and its evidence
classification. This alternative removes the need to estimate the full
defect-subtracted cap remainder directly.

Fix d>=5, q=d-4, nu>0, an actual native periodic mean-zero LH path u
on [S,S+1], S>=0. Let b=S+1, w=(t-S)^(q+1), rho(k)=2*pi*|k|,
and let kappa bound ||u(t)||_2^2 on this window.

## 1. Disjoint finite dyadic shells

For n>=0 set B_n={k: 2^n <= rho(k) < 2^(n+1)} and lambda_n=2^(n*q).
They are finite, pairwise disjoint and cover every nonzero frequency.
Use the nonsharp spectral gap rho(k)>=1. For each n define

  e_n(t)=sum_(k in B_n)|u_hat(k)|^2,
  g_n(t)=sum_(k in B_n)rho(k)^2|u_hat(k)|^2,
  V_n=int_S^b w g_n,
  J_n=2 int_S^b w sum_(k in B_n) Re <f_k,u_hat(k)>.

All these integrals are genuine finite-mode integrals for the original
trajectory. There is no assumption of critical Sobolev membership.

The native modal identities give

  e_n(b)+2 nu V_n=int_S^b w' e_n + J_n.                 (1)

The temporal weight order is q, while the spatial energy in (1)
is ordinary kinetic energy. This is the finite complement identity
with coefficient 1/rho(k)^q on the nonzero shell.

## 2. Positive signed injection receiver

For k in B_n, lambda_n <= rho(k)^q. The scalar time absorption
estimate with any delta>0 gives

  w' lambda_n <= delta*nu*w*rho(k)^2*lambda_n
                         + C_(q,delta*nu),

where C_(q,v)=(q+1)max(1,(q+1)/v)^q.
Indeed, multiply w'-delta*nu*w*rho² by lambda_n<=rho^q if it
is nonnegative; otherwise the left difference is already nonpositive.

Multiply by |u_hat(k)|², sum in a shell, integrate and use (1):

  lambda_n e_n(b)+(2-delta)nu lambda_n V_n
     <= C_(q,delta*nu) int_S^b e_n + lambda_n [J_n]_+.

Here [x]_+=max(x,0). For any finite set I of shell indices the kinetic
integrals on the right sum to at most kappa, because the B_n are
disjoint and the normalized time interval has length one. Thus

  sum_(n in I) lambda_n e_n(b)
   +(2-delta)nu sum_(n in I) lambda_n V_n
     <= C_(q,delta*nu) kappa + sum_(n in I) lambda_n [J_n]_+.

Take delta=1. The proposed quantity is the nonnegative extended sum

  J_q(S,u)=sum_(n>=0) lambda_n [J_n]_+.

Passing through nonnegative Fourier sums, using
lambda_n <= rho(k)^q <= 2^q lambda_n, proves

  ||u(b)||_{dot H^(q/2)}²
     + nu int_S^b w ||u(t)||_{dot H^((q+2)/2)}² dt
    <= 2^q (C_(q,nu) kappa + J_q(S,u)).                (2)

The inequality is an extended-nonnegative statement; no undefined
real sum is interpreted as zero. In particular, if J_q is finite,
both quantities on the left are finite.

On the final half-window w>=2^(-(q+1)). Therefore

  int_(S+1/2)^b ||u(t)||_{dot H^((q+2)/2)}² dt
    <= (2^(2q+1)/nu)(C_(q,nu) kappa + J_q).

A path-dependent unit window before a common finite horizon H, with
the right-hand side uniformly less than half the desired squared
critical threshold, suffices for the native supremum of essential
infima. Kinetic depletion makes kappa small uniformly; a sufficiently
small J_q is the only new nonlinear input. Cofinal finite shell
budgets with a common bound suffice instead of computing the sum.

## 3. Relation to the defect and shell flux

Let Pi_n=-sum_(m<n) J_m, the outward integrated flux from the
finite region rho<2^n. Using the exact finite-region weighted
balance and the physical kinetic defect A gives

  Pi_n-A = e_(>=2^n)(b)+2nu int w g_(>=2^n)
                            - int w' e_(>=2^n).

Every term is finite, by kinetic and gradient Parseval. Dominated
convergence in the physical energies gives Pi_n -> A for each
fixed path and window. The increment is

  Pi_n-Pi_(n+1)=J_n.

Thus J_q is a geometrically weighted sum of the positive drops
of the signed flux, not of its unsigned triadic magnitude.

A quantitative tail diagnostic follows by splitting the interval at
t-S=(q+1)/(delta*nu*2^(2n)). On the later part, w' e_tail is at most
delta*nu*w*g_tail. On the earlier part its integral is at most
kappa*((q+1)/(delta*nu*2^(2n)))^(q+1). Consequently

  e_tail(b)+(2-delta)nu int w g_tail
    <= [Pi_n-A]_+ + kappa*((q+1)/(delta*nu))^(q+1)*2^(-2n(q+1)).

Multiplication by lambda_n makes the error geometrically summable.
Conversely [Pi_n-A]_+ <= e_tail(b)+2nu int w g_tail.
The geometrically weighted one-sided defect flux moment and the
weighted critical energy plus terminal q/2 energy are therefore
equivalent finiteness conditions (up to constants and the finite
kinetic error). Telescoping the signed flux and using Pi_n -> A
also yields

  [Pi_n-A]_+ <= sum_(m>=n) [J_m]_+.

This holds in extended nonnegative reals whether or not the sum on
the right is finite.

## 4. Exact strength, and an honest obstruction

There is a converse to (2) for finiteness. By (1) and w'e_n>=0,

  [J_n]_+ <= e_n(b)+2nu V_n.

Hence

  J_q <= ||u(b)||_{dot H^(q/2)}²
             +2nu int w ||u(t)||_{dot H^((q+2)/2)}² dt.

Thus on a fixed window J_q<infinity is equivalent to the weighted
critical energy and terminal lower-order trace moment being finite.
It is not a proof of those moments, nor a weaker regularity result
that would automatically follow from ordinary energy.

For example, the scalar sequences J_n=2^(-n*q)/(n+1) are summable
for q>0 and produce a convergent Pi_n, but
sum lambda_n [J_n]_+ diverges. This example only demonstrates the
logical insufficiency of summability and convergence of flux; it
is not asserted to be an NSE solution.

A useful sufficient quantitative hypothesis is a uniform, genuinely
summable envelope for the positive signed shell injection, e.g.

  [J_n]_+ <= eps * C_delta * 2^(-n*q) (n+1)^(-1-delta),

where delta>0 and C_delta is chosen so that the resulting weighted
sum is <=eps. This must be obtained on the actual native paths and
on late windows within a common horizon. Finite observations at
arbitrarily large but isolated cutoffs do not establish this bound.

The remaining O2 task is to prove such quantitative positive signed
shell depletion, or another implication sufficient for uniform
critical admission in d>=5. No universal closure is asserted.
