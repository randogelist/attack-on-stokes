# ZETA7 L1 RNG proof template library — first batch

Branch main. B-Tier prepared source and paper derivation.
Parent: ZETA7_L1_RNG_REGISTRY_uncompiled.md.
Independent source edges published at bc5133039b59049c538221b18810f7a02b3c0317.
No hit search, numerical experiment, native compilation or certification.

## 1. Local canonical denominator cap

For the exact normalized moment determinant F in Q[X], its coefficient
denominator D is the LCM of reduced coefficient denominators. Thus

    v_p(D) <= B
    iff forall i in support(F), v_p(den(F.coeff i)) <= B.

The reverse implication follows by the valuation of an LCM (maximum);
the forward implication follows by divisibility. This is an exact
determinant-coefficient certificate and retains all cancellations.
It is not a proof of the desired uniform coefficient cap for any seed.

A matrix proof template may instead construct an integral polynomial
pencil M and a positive integer d with det(M), mapped to Q[X], equal
to d*F. Then D divides d, so v_p(D)<=v_p(d). The bound is valid for
the actual F, not a surrogate matrix. This provides a concrete interface
for integral row/lattice clearing and future higher Smith-layer rules.

## 2. Finite height gate for the whole scale tail

A growth rule is a+ceil(b*K/[d*max(p,1)^e]), with d>0.
For all K,p its value is at most a+1+(b/d)*K, and if b=0 it is exactly a.
On a cell (l,r] with integer q>0 and q*l>=1, p/K>l implies K<=q*p.
For e>=1 the growth rule is at most a+1+b*q/d, independently of K.

Choose for each cell an integer q satisfying q=0 (no proportional lower
bound used) or q*l>=1. The source computes an affine rational cap for
each growth rule, multiplies depth and rank caps, and sums over matching
rules to obtain C+L*K+T*K^2 with all three coefficients nonnegative.
The finite rational gate checks

    N>0, T=0, C+L*N <= height*N.

As C>=0 and N>0, the last inequality implies height>=L and
C<=(height-L)*N<=(height-L)*K for K>=N. Therefore the exact
rank-budget expression is <=height*K throughout the tail.
No sample-based extrapolation occurs.

This template is sufficient, not complete. In particular at the
zero-left cell q=0, the positive-exponent constant-cap rule does not
apply. Some legitimate sublinear or other asymptotic growth rules
will be rejected. Further subpolynomial templates are separate work.

## 3. Shared PNT adapter

The ordinary theta PNT states: for each epsilon>0, eventually
|theta(x)-x|<=epsilon*x. It implies, uniformly for t in [0,1],
|theta(t*K)-t*K|<=epsilon*K for large K. Indeed split at a fixed X:
for t*K>=X use the relative bound; for t*K<X use
|theta(t*K)-t*K|<=theta(X)+X and increase K.

For a valid profile cell (l,r], the actual window is exactly the
difference between primes <=floor(r*K) and primes <=floor(l*K).
The p<=K/5 cutoff is redundant because r<=1/5.
Thus windowMass=theta(r*K)-theta(l*K). Apply uniform scaled error
at epsilon/2 to both endpoints to obtain windowMass<=(r-l+epsilon)*K.
This is a fixed-window classical result, not a growing-modulus GRH
or AHVRPNT assumption. The adapter exposes ThetaPNT as a shared proof
argument, not a global axiom.

The repository already vendors the classical PNT donor in
attack-on-zeta/NativeImports/StrongPNT/PrimeNumberTheoremAnd/MediumPNT.lean
(theorem MediumPNT for psi) and StrongPNT.lean (theorem StrongPNT).
The current package has not attached or compiled the cross-package
psi-to-theta proof. No dependency lock is modified here.

## 4. Integer exceptional-bucket template

For the actual bucket none let E_K=product p^B(K,p), using the
rank-budget exponents. The local matrix cap implies actual exceptional
weighted cost <=log E_K. A sufficient uniform tail certificate is

    v>0, u/v<=sigma, E_K^v <= 2^(u*K^2).

Taking logarithms and using log 2<=1 gives actual cost <=sigma*K^2.
The gate uses integer arithmetic; it is deliberately conservative.
Proving the inequality eventually on the same cofinal scales is still
required. Neither a single finite success nor numerical testing admits it.

## 5. Combined proof packet

ProofTemplates.Packet contains a finite height cutoff and multiplier
vector, their exact height-gate proof, an integer exceptional allowance,
a proof of the actual coefficient caps on all generated scales, an
eventual integer exceptional-product proof, and actual determinant
positivity and analytic decay proofs. The shared ordinary PNT
attachment supplies the fixed-window obligation. Assembly builds the
existing RemainingProofs structure rather than adding new RE axioms.

The endpoint is

    Zeta7Spine.L1RNG.ConcreteRegistry.ProofTemplates.ZETA7_L1_RNG_TEMPLATE_IMPLICATION

and the opt-in target is +Zeta7L1RNGTemplates_uncompiled:leanArts.

Open construction work: attach ordinary PNT source, derive symbolic
coefficient-cap templates from actual matrix transformations, prove
exceptional product and analytic estimates for the generated families,
and implement a terminating proof-object checker. No inhabitant of a
successful proof packet is asserted. The existing worker-01 request
is bound to the earlier master root, not this extension.
