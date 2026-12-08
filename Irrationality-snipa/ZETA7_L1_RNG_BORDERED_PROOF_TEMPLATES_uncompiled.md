# ZETA7 L1 RNG — bordered rank and analytic factor proof templates

Branch main. B-Tier prepared source and on-paper derivation.
Parent: ZETA7_L1_RNG_PROOF_TEMPLATES_uncompiled.md, bffdc198d86f44891f3df9b71161d5b0acbc2633.
No hit search, numerical experiment, compilation or certification.

## 1. Rank-layer proof rule

Fix the actual normalized moment polynomial F_K in Q[X] and prime p.
Write R_p for the subring of rationals with reduced denominator prime to p.
A certificate consists of polynomial matrices

    A in M_h(R_p[X]), U in M_(h,r)(R_p[X]),
    V in M_(r,h)(R_p[X]), b_1,...,b_r in N.

Form the auxiliary diagonal D=diag(p^b_j) and E=diag(p^(-b_j)).
The single exact determinant identity required of the certificate is

    det(A-U E V) = F_K or -F_K.

In the intended pole-adapted characteristic pencil, A contains XI and
the integral part, and U E V represents the actual nonintegral remainder.
The sign allows the positive leading-coefficient normalization rather than
assuming that its leading coefficient is always +1.

Set M=[A U; V D]. Left multiply by [I -UE; 0 I], whose determinant is one.
Since ED=I, the result is [A-UEV 0; V D]. Thus

    det M = (product_j p^b_j) det(A-UEV).

Every entry of M belongs to R_p[X]. Choose a common positive integer
entry clearer d, the product of the canonical entry denominators. Each
factor is p-unit. Then dM is integral, and its determinant Q satisfies

    Q = d^(h+r) det M
      = +/- d^(h+r) (product_j p^b_j) F_K.

The canonical denominator divides that positive integer multiplier
(use -Q if necessary). Hence

    c_K(p) <= sum_j b_j.

If a rank-r_j correction has depth b_j, repeat b_j on r_j auxiliary
directions. The total is sum_j b_j*r_j. This is the intended finite
rank rule, now with an explicit determinant construction. It handles
every p-adic precision level represented in the certificate. No
Kummer congruence, independent surrogate determinant, or loss of the
harmonic diagonal is allowed.

The prepared Lean module BorderedRankTemplate_uncompiled.lean proves
the general clearing and elimination rules and binds them to the
actual normalized moment polynomial. A seed-specific proof still
must exhibit the matrices and the exact determinant identity on
every admitted scale. Nothing proves that a useful small-rank
factorization exists for the actual CRT family.

## 2. Analytic factor split and rational gate

Let G_K be the raw moment determinant, L_K=|lc G_K|, and D_large(K)
the actual large-prime factor defined from the canonical denominator.
For z=Re(riemannZeta 7), raw positivity implies L_K>0 and

    f_K = G_K(z)/L_K * D_large(K)
    log f_K = log G_K(z) - log L_K + log D_large(K).

The existing LeadingCoefficientBridge gives L_K as the explicit
product of j^6*|W_K(-j^2)| over poles, provided the poles are distinct
and positive and the numerator does not vanish at them.

A seed certificate may give independent rational rate bounds E,C,L
for log G_K(z), log L_K and log D_large(K), divided by K^2,
with arbitrary positive slack in the correct direction. The finite
gate E-C+L<=-A, A=25493/72000, then suffices for the earlier
arbitrary-slack analytic estimate.

The recommended variant instead bounds the centered normalized
energy log G_K(z)-log L_K by E*K^2, and the large-prime term by L*K^2.
This avoids requiring separate finite raw/leading limits when both
have K^2 log K terms. Its exact gate is E+L<=-A.
Apply both eventual bounds with half the requested slack, on the same
decoded cofinal scales. Raw positivity remains a proof requirement.
Neither the earlier paper energy estimate nor a numerical determinant
bound is automatically transferred to the changed CRT selector.

## 3. Combined receiver

MatrixAnalyticPacket.Packet refines the existing proof packet with
actual bordered matrix certificates (all admitted scales, actual
small-support primes), the exact rational height gate, the exceptional
integer-product proof, and the normalized analytic components.
The shared classical theta-PNT proof remains an explicit attachment.

Endpoint:
    Zeta7Spine.L1RNG.ConcreteRegistry.MatrixAnalyticPacket.
      ZETA7_L1_RNG_BORDERED_IMPLICATION

Opt-in target: +Zeta7L1RNGBordered_uncompiled:leanArts.

Next work is to derive actual symbolic matrix transformations, positive
integral representations, uniform normalized energy and large-prime
bounds and the classical PNT donor attachment. This is a receiver
and proof-template design, not an accepted finite proof packet.
The old worker-01 request is unaffected. No new request is submitted.
All added Lean files remain _uncompiled.
