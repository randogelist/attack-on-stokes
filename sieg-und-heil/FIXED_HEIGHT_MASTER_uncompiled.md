# Fixed-height atomic Poisson master — UNCOMPILED

Preparation baseline: 5a90bd7fbed82643c77cfb60a6b04a73e1a41205. New modules only. Existing files, default
targets and canonical evidence index are unchanged. No native submission,
Lean/Lake execution, audit execution or evidence promotion.

## Exact fixed-height reduction

Take y = 1/4 and K(m,n) = y^2/((n-m)^2+y^2). Its diagonal is 1.
For k=|n-m| >= 1,

    K(m,n) <= 1/(16 k^2)
           <= (1/8)(1/k - 1/(k+1)).

There are at most two sites at each distance k. The reciprocal gap sums
telescope to 1 separately on the left and right, hence

    sum_{n!=m} K(m,n) <= 1/4.

This deliberately uses a slightly weaker explicit constant than the
Basel-sum bound pi^2/48. For two masses in the common dyadic envelope,

    |(P(a)_m-P(b)_m)-(a_m-b_m)| <= (1/4) sup_n |a_n-b_n|,

    sup_n |a_n-b_n| <= (4/3) epsilon
        if every |P(a)_m-P(b)_m| <= epsilon.

For convergence one needs only convergence at each individual fixed-height
probe. The envelope makes the tail of the mass error uniformly small;
a finite prefix of probe errors then controls the full mass error via the
same contraction. Thus pointwise probe convergence implies uniform encoded
mass convergence, and logit decodes each original real coordinate.

## Master integration

Use the existing global zero-line defect and four-sector packed tower
from IndependentNormalizedMasterClosure. The new logistic transform is a
different analytic encoding of the same raw coordinates, not equal to the
rational-squash transform or original completed-L logarithmic derivative.

    repaired master AHVR
    <-> four retained GP coordinates
    <-> packed coordinate convergence
    <-> fixed-height imaginary probe convergence
    <-> constructed normalized Herglotz convergence.

The capstone also receives the existing dense-chart construction as an
alternative to supplying ApproximateSharpPresentation directly.
Its local norm estimates and literal chart coverage still require proof.

The V34 arithmetic providers and all other source-only dependencies remain
uncompiled. There is no claim of actual vanishing, RH, Goldbach, TPC,
Dickson, Hardy–Littlewood, or AHVRPNT. The inverse stability bound concerns
encoded masses; logit is not globally Lipschitz on (0,1).

## Future native checks

    +MasterPackage.FixedHeightPoissonEdges_uncompiled:leanArts
    +MasterPackage.FixedHeightMasterEdges_uncompiled:leanArts
    +MasterPackage.FixedHeightAudit_uncompiled:leanArts

No new axiom, sorry, or admit. Audit commands in the file are unexecuted.
