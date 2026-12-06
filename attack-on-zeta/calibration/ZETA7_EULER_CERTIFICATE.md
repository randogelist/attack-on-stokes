# Zeta(7): exact Euler-enclosure cofinal certificate

Status: B-Tier paper derivation and PREPARED_SOURCE.
Target: +OddZetaConditional.Zeta7EulerCertificate:leanArts.
This standalone receiver imports the baseline actual zeta definition;
it does not import PhaseData instances, SoftAxioms, the residue chain
or any still-pending new receiver. No new custom axiom or sorry.

## Classical enclosure (paper proof)

Write d_j=sum_(r=0)^j (-1)^r binom(j,r)/(r+1)^7.
The elementary gamma integral 1/(r+1)^7 =
1/720 integral_0^infty t^6 exp(-(r+1)t) dt gives
  d_j = (1/720) integral_0^infty t^6 exp(-t)(1-exp(-t))^j dt.
Hence 0<=d_j<=1. By nonnegative sum/integral interchange and the
geometric series,
  sum_(j>=0) d_j/2^(j+1)
    = (1/720) integral_0^infty t^6 exp(-t)/(1+exp(-t)) dt
    = sum_(n>=1) (-1)^(n-1)/n^7
    = (63/64) zeta(7).
For the second equality, termwise integration of the alternating
exponential expansion is justified by absolute integrability of the
sum of term norms, sum_(n>=1) 720/n^7<infty. The last equality follows
by separating the even terms from the absolutely convergent zeta sum.
Therefore the lower enclosure from J terms has remainder between
zero and (64/63)2^(-J).

Use Q=(J!)^7, D=63*2^J*Q, W=64*Q. For j<J and r<=j,
r+1 divides J!, so the integer
  C_j=sum_(r=0)^j (-1)^r binom(j,r)*(J!/(r+1))^7
is exactly Q*d_j. Put A=64*sum_(j=0)^(J-1)2^(J-j-1) C_j.
Then
  A/D <= zeta(7) <= (A+W)/D.
The statement EulerEnclosure is the exact Lean provider for this
paper proof. That analytic derivation has not yet been formalized
and is not declared as an axiom.

## Exact finite certificate

Let F=k!, B=2^(k*k), b=floor(F*A/D), r=F*A mod D.
The integer test accepts iff
  B*r >= D
  B*(r+F*W)+D <= B*D.
Equivalently the whole interval satisfies
  b+1/B <= F*A/D <= F*(A+W)/D <= b+1-1/B.
The source checks the equivalent cross-multiplied cell inequalities
using exact Int and Nat arithmetic. No floating point, no determinant
and no prime is required. Taking b=floor(F*A/D) is executable.

A sufficient width selection is J>=k*k+ceil(log_2(k!))+2:
F*(64/63)*2^(-J) < 1/B. Choosing more terms narrows the interval.
The direct partial-sum/integral bounds
  1+1/128 <= zeta(7) <= 1+1/96
already give 6+3/64 <= 6*zeta(7) <= 6+1/16.
With J=12 the width of the factorial-scaled Euler enclosure is
6*(64/63)/4096, so both endpoints are strictly inside
[6+1/512,7-1/512]. Thus k=3,J=12 is a paper-certified finite
passing example. The Lean source includes a decidable arithmetic
example at these inputs; its native execution remains unchecked.
This rules out rational denominators dividing 3!, not all denominators.

## Soundness and cofinal closure

For a successful check and the enclosure theorem,
  forall z in Z, |k! zeta(7)-z| >= 2^(-k*k).
Any rational x=a/b has k!*x in Z for all k>=b. Consequently the
actual cofinal arithmetic certificate
  forall N, exists k>=N, exists J, eulerCheck(k,J)=true
implies irrationality without PhaseData, RH, HVR, Jensen, Vaughan
or other custom research providers.

For the previously selected phase P, at m=k*k the existing
phase error is eventually <2^(-m-1), so the above separation
implies dist(alpha_m,Z)>=2^(-m-1). This supplies the original
square residue check cofinally. The phase adapter is derived on
paper only and not included in this standalone module.

Conversely, cofinal success for this enclosure test is equivalent
on paper to irrationality: if for every sufficiently large k
no J passes, then since the enclosure width tends to zero as
J->infty, dist(k!*zeta(7),Z)<=2^(-k*k) eventually.
Factorial locking makes the value rational. The converse needs
strict margins only when approximating with finite intervals:
if dist>1/B, sufficiently large J passes; hence no passing J
implies dist<=1/B. There is no inference of cofinality from
one finite successful test or an arbitrary number of successful
finite tests.

## Remaining research

The exact integer test and the denominator-clearing receiver
are the prepared Lean work. The classical EulerEnclosure provider
is paper-derived and still needs native formalization. The only
substantive arithmetic obligation is CofinalEulerCertificate.
The current phase-free route is computationally simpler, not an
unconditional proof. An independent proof that the integer
inequalities succeed at unbounded k remains absent.

No local Lean/Lake/kernel audit, explicit hashing, new worker
assignment, native submission, macro goal or provider pin change.
