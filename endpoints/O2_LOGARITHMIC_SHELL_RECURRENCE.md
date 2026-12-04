# O2 — logarithmic signed shell recurrence and positive-measure admission

Status: on-paper theorem and new sufficient nonlinear condition.
Universal O2 admission in d>=5 remains open. This is not a native
compiler receipt or final certification.

This replaces the attempt to absorb the signed work on EVERY short
parabolic cell by a bound for the occupation of large critical shell
amplitudes on late unit windows. It uses the actual native finite-mode
momentum identity. No total critical time integral is assumed.

## 1. Physical shell energy and the exact logarithmic balance

Fix d>=5, q=d-4, nu>0, an admissible datum a and an actual native
periodic mean-zero LH path u. Use the existing angular radii
rho_k=2*pi*|k|, lambda_n=2^n, and finite disjoint shells

    S_n={k:lambda_n<=rho_k<2 lambda_n},   n>=0.

They cover every nonzero frequency by the nonsharp spectral gap one.
Define the ordinary shell energies, genuine shell dissipation, and
instantaneous signed shell work:

    e_n(t)=sum_(k in S_n) |z_k(t)|^2,
    g_n(t)=sum_(k in S_n) rho_k^2 |z_k(t)|^2,
    j_n(t)=2 sum_(k in S_n) Re <convForce(k,t),z_k(t)>.

These are finite sums on the original physical trajectory. The exact
native modal primitive, pressure pairing, and finite-dimensional
product rule give, on every closed nonnegative finite time slab,

    e_n is absolutely continuous,
    e_n' + 2nu g_n = j_n   a.e.

The signed work j_n is genuinely integrable. This identity does not
differentiate the full physical kinetic energy and needs no good-time
restart at the endpoints. Notice that

    lambda_n^2 e_n <= g_n <= 4 lambda_n^2 e_n.

Set y_n=lambda_n^(d-2) e_n and fix a single positive number B>0.
The new bounded observable at a shell is

    r_n(t)=y_n(t)/(B+y_n(t)) in [0,1).

The chain rule for the absolutely continuous scalar y_n and the
smooth function log(1+y/B) on y>=0 gives

    lambda_n^(-2) (log(1+y_n/B))'
       = lambda_n^q j_n/(B+y_n)
            - 2nu lambda_n^q g_n/(B+y_n).              (1)

All denominators are at least B, so the fixed-shell integrals are
legitimate. Define

    L_n(t)=lambda_n^(-2) log(1+y_n(t)/B),
    I_n(S,u;B)=int_S^(S+1) lambda_n^q j_n(t)/(B+y_n(t)) dt,
    Z_n(t)=lambda_n^q g_n(t)/(B+y_n(t)).

Then the exact integrated equality is

    I_n = L_n(S+1)-L_n(S)+2nu int_S^(S+1) Z_n,          (2)
    r_n <= Z_n <= 4 r_n.

This is a signed logarithmic shell balance, not an estimate of
absolute instantaneous triadic work. The multiplier depends on
the actual energy of the shell being tested.

## 2. Uniformly small initial and terminal logarithmic penalties

Define E_B(t)=sum_n L_n(t). Let kappa bound the physical kinetic
energy e(t)=||u(t)||_2² on the window. Every shell satisfies
e_n(t)<=e(t), by ordinary Bessel or Parseval.

For 0<alpha<=1 and x>=0,

    log(1+x) <= x^alpha/alpha.

For x>0 this follows by integrating 1/(1+r)<=r^(alpha-1);
the latter inequality follows from r^(1-alpha)<=1+r.
The x=0 case is immediate.

Choose alpha=1/(d-2). Then

    L_n(t) <= (d-2)*(kappa/B)^(1/(d-2))*lambda_n^(-1),

and therefore

    E_B(t) <= 2(d-2)*(kappa/B)^(1/(d-2)).               (3)

The estimate holds at EVERY physical trace time, even if the
full critical Fourier charge is infinite there. It is uniform
over the actual path family.

For S>=2 we may take

    kappa(S)=||a||_2² exp(-2nu*(S-2))

on [S-2,S+1], by the previously derived native exponential
kinetic estimate. In particular E_B(S) and E_B(S+1) become
arbitrarily small at late S, for every fixed B>0.

## 3. Exact infinite signed recurrence budget

Let S_B(t)=sum_(n>=0) r_n(t) in extended nonnegative reals.
The terms are continuous in time. Tonelli and monotone
convergence apply to this nonnegative occupation series.

By (2), I_n >= -L_n(S). Thus the sum of all negative parts
of the signed integrated I_n is finite, by (3). Define

    J_B(S,u)=sum_n I_n(S,u;B) in R union {+infinity}

by its ordered partial sums (or equivalently by subtracting
the finite sum of negative parts from the extended sum of
positive parts). No divergent real tsum is assigned value zero.
This definition needs no prior finiteness of the critical
Sobolev integral or of the occupation integral.

Sum (2) over a finite initial prefix and pass through the
nonnegative Z_n series. The endpoint logarithmic sums are
genuinely finite, so the exact identity is

    J_B = E_B(S+1)-E_B(S)+2nu int_I sum_n Z_n.           (4)

Consequently

    2nu int_I S_B <= J_B+E_B(S)-E_B(S+1)
                  <= J_B+E_B(S).                       (5)

The reverse comparison

    J_B <= E_B(S+1)-E_B(S)+8nu int_I S_B

also holds. Thus finiteness of J_B is equivalent to finiteness
of the saturated occupation integral, not to finiteness of
the ordinary critical squared-norm integral. When finite,
the series of signed integrated I_n is absolutely convergent
since its negative part is already summable.

The identity (4) does not justify summing an unrestricted
instantaneous signed normalized work series before integration.
The prescribed order is integration in time at each finite shell,
then the signed series with summable negative part.

## 4. Positive-measure O2 receiver

Write theta=(nu/(2D))^2 for any fixed D>0 and put

    b=theta/2,    B=b/2^(d-2).

Suppose on a late unit window I=[S,S+1] the integrated
occupation satisfies

    int_I S_B <= 1/4.                                 (6)

Markov's inequality for the nonnegative extended function
S_B shows that the set

    G={t in (S,S+1): S_B(t)<=1/2}

has Lebesgue measure at least 1/2. For every time t in G,
r_n<=1/2 for all n and

    y_n = B*r_n/(1-r_n) <= 2B*r_n.

By monotone summation,

    sum_n y_n(t) <= 2B S_B(t) <= B.

The native extended Fourier charge obeys

    torusSq(d,d-2,u(t)) <= 2^(d-2) sum_n y_n(t) <= b.

This comparison follows directly by applying the shell radius
bound to each finite frequency sum and then taking the supremum;
there is no real conversion of a divergent sum. Thus the original
critical charge is <=b on a set of positive time measure.

A sufficient hypothesis for (6) is

    E_B(S)<=nu/4,   J_B(S,u)<=nu/4.

The first holds uniformly at sufficiently late S by (3).
The second is a signed nonlinear recurrence bound, which can
be positive and need not tend to zero to give this fixed target.

For each admissible a and D>0 the correct common-horizon
quantifiers are:
for every sufficiently late lower bound S0 (or every S0>=2),
there exists a finite H>=S0+1 such that each actual native LH
path with datum a has ONE interval [S,S+1] inside [S0,H]
satisfying the recurrence bound.

With those quantifiers, G is a positive-measure subset of
(0,H) for each path. The essential infimum of its critical
charge on (0,H) is <=ENNReal.ofReal b. Taking the supremum
over the actual path family gives exactly

    Q(periodic d,torusSq d (d-2),nu,H,a)
          <= ENNReal.ofReal b
           < criticalThreshold(D,nu).

This is the native HilbertAdmission target. Empty path families
are harmless (the supremum is zero); weak existence is a
separate MMSM input. No good-time selection for a new solution
is made here: the traces are those of the original path.

In particular, the receiver needs no integrability of the
critical charge on the entire window. If a separate native
restart clause needs a full-measure set of good restart times,
G can intersect that set without losing positive measure.
That restart clause remains O3, not part of this O2 proof.

## 5. Remove remote inner convolution frequencies unconditionally

The logarithmic weight also improves the old inner-frequency
cutoff. At output k in S_n let

    M_n=4 lambda_n^((d-1)/2).

Split the actual projected forcing F_k into near and far parts,
where far means max(rho_j,rho_(k-j))>=M_n, and near is the
finite complementary sum. These are precisely the actual
masked convolutions of the existing remote-forcing construction.

Since rho_k<2 lambda_n<=M_n/2, both input radii in the far part
are >=M_n/2. The actual row Cauchy-Schwarz, projection
contraction and native gradient Parseval give a.e.

    |F_k^far| <= (4 rho_k/M_n^2) g,
    g=||grad u||_2².

The near part has the simpler unconditional estimate

    |F_k^near| <= rho_k e,   e=||u||_2².

Write j_n^near,j_n^far for the two real energy pairings
summed over the finite output shell, including the factor two.
They add to j_n by pressure pairing on the same path.

The lattice count #S_n<=(5 lambda_n)^d, with c_d=5^(d/2),
gives

    sum_(k in S_n)|z_k| <= c_d lambda_n^(d/2) sqrt(e_n).

Use sqrt(e_n)=lambda_n^(-(d-2)/2) sqrt(y_n) and the elementary

    sqrt(y)/(B+y) <= 1/(2 sqrt(B)),  y>=0.

Combining these estimates gives

    |lambda_n^q j_n^far/(B+y_n)|
        <= (8 c_d/sqrt(B))*lambda_n^(d-2) g/M_n²,     (7)

    |lambda_n^q j_n^near/(B+y_n)|
        <= (2 c_d/sqrt(B))*lambda_n^(d-2) e.           (8)

At each fixed n these quantities are measurable and integrable:
the actual full force is integrable and the near part is a
finite continuous coefficient expression. In (7) the gradient
readout is needed only a.e.

Since lambda_n^(d-2)/M_n²=lambda_n^(-1)/16,
the whole sum of absolute far integrated contributions is
at most (c_d/sqrt(B)) int_I g. Choose a good earlier energy
time in [S-2,S-1] and apply the actual later-energy inequality.
It gives int_I g<=kappa(S)/(2nu) for S>=2. Thus

    sum_n |I_n^far| <= c_d*kappa(S)/(2nu sqrt(B)).      (9)

The estimate even bounds the sum of the time integrals of the
absolute normalized far rates. Tonelli is legitimate for this
part. Notice the improved inner cutoff exponent (d-1)/2,
rather than d-1 in the previous quartic memory localization.

## 6. Remove a growing outer prefix unconditionally

From (8), for any integer N>=0,

    sum_(n<=N) |I_n^near|
       <= [2 c_d/(sqrt(B)*(1-2^(-(d-2))))]
                         * kappa(S)*lambda_N^(d-2).

Choose the common deterministic moving index

    N(S)=floor(nu*(S-2)/((d-2)*log 2)).

Then the entire near prefix is bounded by

    [2 c_d/(sqrt(B)*(1-2^(-(d-2))))]
                          * ||a||_2² exp(-nu*(S-2)).  (10)

Thus the only nonlinear contribution not paid by physical
kinetic/gradient decay is the localized signed sum

    J_B^tail(S,u)=sum_(n>N(S)) int_I
                  lambda_n^q j_n^near(t)/(B+y_n(t)) dt.

For each of those infinitely many output shells the inner
convolution is finite, with inputs below M_n.
This series is well-defined in R union {+infinity} because
I_n^near=I_n-I_n^far, the negative part of I_n is summable,
and the absolute far sum is finite by (9).

We have the exact decomposition J_B=J_B^tail+Error_B,
where |Error_B| is bounded by the sum of (9) and (10).
Both errors tend to zero uniformly in the native path family.
This removes fixed and growing outer prefixes and extreme
inner frequencies WITHOUT using the quartic normal form.

Name the new sufficient condition

    LocalizedLogarithmicRecurrenceDepletion(d,nu,B):

for every admissible datum a and every S0>=2 there is a common
finite H>=S0+1 such that each actual path has a unit window
[S,S+1] within [S0,H] on which

    J_B^tail(S,u) <= nu/8.                             (11)

For each D use the specified B=(nu/(2D))² / 2^(d-1).
Take S0 large enough that E_B(S)<=nu/4 and the error in
(9)-(10) is <=nu/8 uniformly. Then (11) gives J_B<=nu/4,
so section 4 proves the desired HilbertAdmission.
No cap limit or full critical-integral bound is needed.

This condition is not asserted unconditionally. Nor is it
asserted logically weaker than every previous sufficient
condition on arbitrarily chosen windows.

## 7. Necessary sustained recurrence if uniform admission fails

There is a useful exact contrapositive at the intended quantifiers.

Suppose HilbertAdmission fails for a particular d,D,nu and
admissible datum a. Thus for every H>0 the native Q is >=theta.
Since b=theta/2<theta, for each such H there must be a native
path p whose essential infimum of the critical charge on
(0,H) is strictly greater than b. This follows from the
definition of supremum; no attainment of Q is required.

On EVERY unit window [S,S+1] inside [S0,H], this same path
then has critical charge >b a.e. Section 4 shows that
S_B(t)>1/2 a.e. on each of those windows. Hence by (5),

    J_B(S,u) >= nu-E_B(S).

Take S0 sufficiently late for E_B(S)<=nu/4 and the absolute
localization error <=nu/8. We obtain the necessary lower bound

    J_B^tail(S,u) >= 5nu/8                              (12)

on every such unit window of the obstructing path.

This is a recurrence alternative on actual nonlinear trajectories,
not a claim that such trajectories exist. If O2 fails, one cannot
explain the failure by a single isolated short-time burst: for
arbitrarily long common horizons there must be an obstructing
path with sustained normalized high-frequency signed supply
on every sufficiently late unit window before that horizon.

The path may change with H. No passage to a single global
obstructing path is justified by this argument.

## 8. Why saturation is a different temporal requirement

The observable S_B is not a disguised critical energy integral.
For example, consider an abstract scalar shell family on a unit
interval, with disjoint smooth nonnegative pulses in high shells.
Choose H_n=lambda_n^(q/2), pulse lengths ell_n=c/H_n, and
y_n=H_n psi((t-t_n)/ell_n), where psi is a fixed nonnegative
smooth bump supported in (0,1) with positive integral.
Choose the intervals disjoint and in the interior; their total
length can be arbitrarily small. Then

    int sum_n y_n = infinity,
    int S_B <= sum_n ell_n,

while e_n=lambda_n^(-(d-2)) y_n and g_n=lambda_n^2 e_n
have bounded kinetic sum and integrable gradient sum, respectively.
The latter follows from sum_n lambda_n^(-q)<infinity.

If signed scalar injections are defined by the exact scalar
balance j_n=e_n'+2nu g_n, the logarithmic endpoints vanish
for those pulses and I_n=2nu int r_n. Thus the signed recurrence
budget is small although the ordinary critical time integral
diverges. This is just an abstract shell illustration; it is
not an NSE solution or a counterexample to the earlier receivers
on other selected windows.

The logarithmic test therefore targets duration and recurrence
rather than the magnitude of an isolated high shell. The remaining
localized signed estimate (11), or a different proof of the
positive-measure trace condition, is still needed on the actual
native trajectories. Ordinary energy estimates do not establish it.

No compiler execution, new branch, hashing, provider pin adoption,
or evidence promotion is made by this note.
