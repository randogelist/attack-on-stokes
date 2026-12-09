# WA07 — exact-relation / finite-block mixing split

Status: B-Tier analytical reduction. No proof closure is claimed.

## 1. Three pressures

For one corrected finite packet of DISTINCT ordinates, let P_full be the full product-torus Gibbs pressure, P_King the Haar Gibbs pressure on the closure of the actual one-parameter orbit, and P_block the finite-time-block pressure.

Identically,

  P_full - P_block
    = (P_full - P_King) + (P_King - P_block).

The first term measures exact-relation geometry. The second measures finite-block equilibration / near relations. WA07 asks only for directional smallness of their TOTAL.

## 2. Exact relation lattice

For frequencies gamma_1,...,gamma_n put

  Lambda = {m in Z^n : m dot gamma = 0}.

The full torus keeps only Fourier mode m=0. The King orbit closure keeps every mode in Lambda. Thus exact relations enter the infinite-time orbit pressure before any finite-block approximation issue appears.

RelationLattice_uncompiled.lean records the literal finite-packet relation predicate and the ordinary quarter-phase compatibility condition.

## 3. Positive-face exact relations

For the ordinary positive face the target phase is (-pi/2,...,-pi/2). It respects every exact relation precisely when

  sum_j m_j = 0 mod 4   for m in Lambda.

This is QuarterPhaseCompatible. When it holds, the maximizing face lies in the orbit closure. Full rational linear independence is therefore stronger than the exact positive-face compatibility actually seen by WA07.

## 4. High-shell exact relations

For a high shell the per-coordinate Bessel argument has scale

  z_gamma = lambda_h |a_gamma|
          ~ sqrt(k_h)/(sqrt(h) log h),

so z_gamma tends rapidly to zero as h grows. For a FIXED integer relation vector m,

  product_gamma I_|m_gamma|(z_gamma)/I_0(z_gamma)

is bounded at small argument by a constant depending on m times product_gamma z_gamma^|m_gamma|.

Therefore every fixed bounded-complexity exact relation is asymptotically negligible on high shells. The upper problem requires a GROWING cloud of exact or near relations whose combinatorial multiplicity compensates for this Bessel suppression.

## 5. Critical high-shell subgoal

Let

  k_h = ceil(4 log(2Yh)),
  V_h ~ log^2(h)/h.

The narrow high-shell target is

  (1/|I_Y|) integral_(I_Y) |Z_(Y,h)(t)|^(2 k_h) dt
    <= [ C (k_h V_h + Y^(-4)) ]^(k_h).

Call this HS. By the existing Li_86 persistence argument, HS gives the needed pointwise shell supremum and hence the WA04 upper tail.

The moment expansion of HS is exactly a signed additive-relation sum over pairs of k_h-tuples. Absolute near-relation counting is impossible at the needed scale; cancellation is essential.

## 6. Practical decomposition of WA07 work

Face sector: quantitative finite-dimensional recurrence / MGF comparison. Lamzouri's ELI mechanism supplies a conditional model for this sector at every fixed positive time-exponent slack.

Upper sector: the critical signed high-shell moment HS, or an equivalent Bessel-Gram upper free-energy bound. This is the genuinely new hard sector.

The singular WA07 endpoint remains one root because the same actual zero orbit and the same Bessel/Gram formalism control both. The split is for proof work, not for capstone assumptions.

## 7. Exact-relation versus near-relation evidence

A future proof should not aim first at full LI of the zero ordinates. That is stronger than needed in two ways:

1. positive-face exact relations need only be quarter-phase compatible;
2. fixed-complexity high-shell relations are already Bessel-suppressed.

The critical target is quantitative control of the GROWING relation entropy at k_h ~ log(Yh), including near relations at resolution 1/Y.

This is the most localized statement of the remaining upper problem currently available in the project.
