# AHVRPNT quarter-gap frontier (B-Tier)

The actual von Mangoldt coefficient supplies the prime/nonprime spectral gap.
For n>=2, Lambda(n)/log(n) is 1 at primes, 1/k at prime powers p^k (k>=2),
and 0 elsewhere. Thus the exact threshold 1/2 detects primes. The new
Lean module PrimeQuarterGap proves this through the literal Mathlib
von Mangoldt identities, with no imported AHVRPNT hypothesis.

For any exact finite dual family D let r=z/log(n) and
d=pi*(primeStatistic-zeroStatistic)(D_(X,n))/log(n).
The earlier readout identity gives r-d=Lambda(n)/log(n).
The score min(r-3/4,1/4-|d|) is strictly positive iff n is prime
and |d|<1/4. The quarter radius is sharp as a uniform two-class
separator; the two exact values 1 and 1/2 meet at 3/4 when errors
of 1/4 are permitted. For soundness alone only d<=1/4 is required
when r>3/4; negative error is not dangerous.

The cofinal minimum of two coordinate scores gives the TPC receiver.
Under cofinal uniform quarter accuracy, TPC is equivalent to the
cofinal score condition, not implied by accuracy alone.
The receiver uses the earlier classical-choice logarithmicDualTests.
No new axiom or sorry is introduced. Fixed-test AHVRPNT convergence
does not by itself establish the required cofinal pair positivity.

## Quantitative alternative finite dual (on paper)

The existing translation annihilator proof constructs exact duals but
does not control their norms. For X>=2, write omega_m=log(m),
sigma_X=1/2+1/sqrt(log X), T=16X and choose the normalized triangular window

    phi_T(t)=(1/T) max(0,1-|t|/T).

Its cosine transform is F_T(0)=1 and
F_T(u)=2(1-cos(Tu))/(T^2 u^2) for u!=0.
It is nonnegative, bounded by 1, and for u!=0 bounded by 4/(T^2 u^2).

On indices m,n in {2,...,X} put

    B_mn=2 integral phi_T cos(omega_m t) cos(omega_n t) dt
        =F_T(omega_m-omega_n)+F_T(omega_m+omega_n).

The off-diagonal logarithmic gap is at least |m-n|/X, and the sum
of positive frequencies is at least the absolute difference.
So B_mn<=8X^2/(T^2 |m-n|^2) for m!=n.
The diagonal defect B_nn-1<=4/T^2, using 2log(2)>=1.
The elementary bound sum_(j>=1) 1/j^2 <=2 gives
both the row and column norm bounds

    ||B-I||_infty, ||B-I||_1 <=33X^2/T^2 =33/256 <1/4.

Thus B is invertible by the Neumann series and
||B^(-1)||_1 <= 1/(1-33/256)<4/3.
Define the prime-independent, well-conditioned exact dual tests

    f_(X,n)(t)=2 n^sigma_X phi_T(t)
                sum_(m=2)^X (B^(-1))_mn cos(omega_m t).

Direct matrix multiplication gives
m^(-sigma_X) integral f_(X,n) cos(omega_m t) dt=delta_mn.
The tests have compact support [-16X,16X] and

    ||f_(X,n)||_1 <= (8/3)n^sigma_X,
    ||f_(X,n)||_infty <= (8/3)n^sigma_X/(16X).

These are B-Tier estimates, not yet Lean declarations. This is a
different exact dual family from the previously selected translation
family, so the receiving theorem would be instantiated with this
family only after its own formal construction.

For the literal AHVRPNT defect on the base tests define

    Delta_X,m=(primeStatistic_X-zeroStatistic)(phi_T cos(omega_m t)),
    Delta_X=max_(2<=m<=X)|Delta_X,m|.

Linearity and the column norm bound yield

    |d_X,n| <= (8pi/3) (n^sigma_X/log n) Delta_X.

For X>2, in the upper half of the cutoff (X/2<=n<=X),
a sufficient uniform quarter-accuracy rate is

    Delta_X < (3/(32pi)) log(X/2) / X^sigma_X.

Because X^sigma_X=sqrt(X)*exp(sqrt(log X)), this is a genuinely
moving-window, growing-frequency estimate, much stronger than the
fixed-test convergence supplied by AHVRPNT. Accuracy still does not
force the two readouts to exceed 3/4 on a shifted pair. That second
spectral positivity obligation is the essential arithmetic correlation
problem. Neither is asserted as a consequence of AHVRPNT here.

## Evidence boundary

The sharp scalar gap and conditional receiver are prepared Lean source,
not a native pass. The Gram conditioning and its moving-band estimate
are proved on paper only. No unconditional TPC proof, provider-pin
change, MMSM goal change, local Lean execution, explicit hashing, or CI
polling. Target: +AttackOnTPC.QuarterFrontier:leanArts.
