# V40 — Quantitative Weil tail and the one-point obstruction

Status: B-Tier mathematical receiving argument and uncompiled Lean source.
No native work check, final certification, new AX declaration, or theorem
binary admission is asserted.

## 1. Quantitative spectral tail

Use the existing AttackOnTPC.WeilKernel sinc-square test, with isolation
radius d_n = half the minimum adjacent logarithmic frequency gap. Write

    T(M) = sum_{|gamma| > M} m_gamma/(1+gamma^2),
    F(n) = readoutScale(n) * envelope(n)
         = sqrt(n)/log(n) * (d_n + 4/d_n), n >= 2.

The cutoff is 1 on [-M,M], between 0 and 1 elsewhere, and vanishes
outside [-M-1,M+1]. The existing test bound and absolute summability
therefore give the exact inequality

    |middleReadout(M,n) - weilReadout(n)| <= F(n)*T(M).

The classical explicit-formula and principal-RH premises identify
weilReadout(n) = Lambda(n)/log(n). Any sound upper budget B(M)>=T(M)
gives the lower enclosure L(M,n)=middleReadout(M,n)-F(n)*B(M).
The strict condition L(M,n)>1/2 certifies prime n, including exclusion
of all proper prime powers. Both n and n+2 may be certified at one M.

The adjacent log differences give

    1/(2(n+1)) <= d_n <= 1

by log(x)<=x-1, applied to (n-1)/n, n/(n+1), and (n+1)/n.
Thus

    F(n) <= 9(n+1)*sqrt(n)/log(n).

Suppose an explicit zero-count upper bound is supplied in the convention
N_*(H)=sum_{|gamma|<=H} m_gamma <= C H log(2H) for H>=1, including
both signs and multiplicity. For M>=1, dyadic shells give

    T(M) <= sum_{j>=0} C(2^(j+1)M)log(2^(j+2)M)/(2^j M)^2
         = (4C/M)log(8M).

Consequently for 2<=n<=X+2 a common conservative bound is

    F(n)B(M)
      <= 36 C (X+3) sqrt(X+2) log(8M)/(M log 2).

For M=(X+2)^2 this tends to zero as X grows. If F(n)B(M)<1/4,
every true prime n in the finite range has L(M,n)>1/2 because
L(M,n)>=1-2F(n)B(M). Nonprimes never pass the lower threshold.

This is a quantitative sufficient height choice, conditional on a
certified zero-count bound, complete zero data through M+1, the explicit
formula and principal RH. It is not a complexity improvement over
ordinary primality testing. Evaluation of the finite zero statistic and
the archimedean correction would also require certified numerical error
enclosures; the Lean candidate uses exact real values. The native source
proves the tail inequality and qualitative fixed-coordinate completeness;
the polynomial estimate and dyadic count bound are on-paper here.

## 2. First-moment information cannot imply a strict two-point margin

At every fixed wheel q, arbitrary nonnegative residue profiles alpha(r)
and beta(r) admit a simple deterministic alternating-block realization.
On m=q*j+r, set a(m)=2 alpha(r) for even j and zero otherwise;
set b(m)=2 beta(r) for odd j and zero otherwise. Every residue mean tends
to its prescribed value, and a(m)b(m)=0 for every m. This is the finite
profile obstruction formalized in WheelFirstMomentObstructionV40.

There is also a stronger on-paper obstruction to using all fixed
arithmetic-progression first moments alone. It uses a single sequence
supported on a subset of the actual primes.

Let theta(n)=log(n) times the prime indicator. Remove n<5. For each
m>=0 independently choose one of the two sites 6m+5 and 6m+7 with
probability 1/2. Define f(n)=2 theta(n) at the chosen site and zero at
the other. Set f(n)=0 for n<5 and all other residue classes. Each prime
>=5 belongs to exactly one site in this disjoint pairing. Every possible
twin pair with start >=5 lies in one such cell. Therefore

    f(n)>=0, f(n)<=2 log(n) for n>=2,
    f(n)>0 implies n is prime,
    f(n)*f(n+2)=0 for all n.

For a fixed modulus q and residue r, let S_{q,r}(X) sum f(n) over
1<=n<=X with n=r mod q. Its expectation is the corresponding prime-log
sum with the finite primes below 5 deleted. The contributions from
different cells are independent. Each cell has absolute contribution
bounded by 2 log(X+2) and there are O(X) cells; hence

    Var(S_{q,r}(X)) = O(X log^2(X+2)).

By Chebyshev's inequality, along X=k^2 the probability of a normalized
error exceeding any fixed epsilon>0 is O_epsilon(log^2(k+2)/k^2).
The sum over k converges. Borel-Cantelli, then the countable
intersection over q,r and epsilon=1/l, shows almost surely simultaneous
convergence of all normalized progression sums to their expected
limits. Nonnegativity and (k+1)^2/k^2 -> 1 extend convergence from
squares to all X. The classical fixed-modulus PNT in progressions
identifies those limits as 1/phi(q) for reduced classes and 0 otherwise.

Thus there exists a single nonnegative prime-supported weight with all
the classical one-point AP limits but identically zero shifted product.
This does not contradict any theorem about the literal von Mangoldt or
prime-log weights: f differs from them. It is not a counterexample to
exact spectral reconstruction, RH, or the full AHVRPNT hypothesis.
It proves only that abstract fixed-progression first moments and
nonnegative prime-supported weights (even O(log n) weights) are
insufficient for a positive two-point margin.

## 3. Frontier decision

The remaining useful research input must concern the actual two-point
spectral correlations, or a stronger arithmetic property not implied
by those first moments. The V39 growing-wheel boundary is not excluded
by first moments alone. V40 gives a sound finite alternative to
normalized growth: cofinal positive lower readouts for both sites,
with any sound vanishing tail budget, are equivalent to literal TPC
under the named explicit-formula hypotheses.

Neither the cofinal positivity nor the numerical zero-data certification
is supplied here. No prior evidence flags, workflow pins or project
goal are changed.
