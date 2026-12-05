# Finite arithmetic budget — second stage

Status: B-Tier derivations and prepared uncompiled Lean proof candidates.
The earlier request collatz-frontier-aggregate-08e30cd-e04-r3 was published
on Test main at 6f528e60bc4b3ceda17151b07ad952bf47e7d318. No status
poll or compiler result is asserted here. It cannot certify this later
revision. No new request is created in this batch.

## Exact finite reductions

Let L=log X, P=pi(X), theta=theta(X), and define

    Delta_X = sum_(p<=X) (L-log p) = P L-theta,
    E_X = sum_(m<=X, m not prime) Lambda(m).

For the literal pair law with shifts 1..H, the arithmetic pushforward
equals windowMass: every input prime has at most one shift leading to a
specified output n. This gives native_primeWindowKernelIdentity.

Inserting L/X between 1/P and log p/X in the absolute difference,
and then summing over primes, gives

    primeMangoldtDefect(X)
        <= |1-theta/X| + 2 Delta_X/X + E_X/X.

For interior H+2<=n<=X put a=n-H-1. The actual window mass is
(psi(a+H)-psi(a))/(XH), and the reference mass is 1/X. These indices
inject into starts X. The squared error sum is bounded by the stated
Selberg variance, and Cauchy–Schwarz gives sqrt(V/(XH^2)). There are
at most 2H+1 boundary indices, each with discrepancy at most
(1+log X)/X, by Lambda(m)<=log m and at most H input indices.
Thus native_mangoldtWindowVarianceBound has an elementary proof
candidate, without an external finite variance assumption.

## Sharper scalar bound (on paper)

From theta(X)=X+O(sqrt X log^2 X), one has theta(y)=O(y) and
pi(y)=O(y/log y) for all y>=2 (separate primes <=sqrt y). The
log-deficit term has a stronger rate than the previous split:

    Delta_X = O(X/log X).

Indeed primes <=sqrt X contribute at most sqrt X log X. Partition
the others by X/2^(j+1)<p<=X/2^j with p>sqrt X. On a nonempty
band, its upper endpoint exceeds sqrt X, and log(X/p)<=(j+1)log 2.
Its count is at most O(X/(2^j log X)), uniformly in j. Summing
(j+1)/2^j over j>=0 proves the bound. Proper prime powers contribute
E_X=O(sqrt X log^2 X). The latter follows by summing p<=X^(1/k)
over 2<=k<=log_2 X and bounding the log weights by log X.

Thus primeMangoldtDefect(X)=O(1/log X), and under the discrete
Selberg estimate, for H=1+ceil(log^4 X),

    windowDefect(X,H)=O(1/log X).

This improves the arithmetic term alone. The total comparison rate
remains O(sqrt(log log X/log X)), limited by the coalescence input.

## Receiving theorem

AHVRPNT_COLLATZ_TOTAL_VARIATION_finite_budgets replaces the
general DynamicsAdapter and ArithmeticAdapter by explicit scalar
budget absorption predicates. The latter are derived on paper,
not yet implemented as premise-free Lean lemmas. The 2026
coalescence input has its precise local residue statement;
the RH-to-Selberg and RH-to-theta bridges remain external.
The historical AHVRPNT-alone-to-RH bridge is not supplied.

No Mazur, universal Collatz or conclusion axiom has been added.
No local Lean, Lake, kernel audit, hashing, or evidence promotion.
