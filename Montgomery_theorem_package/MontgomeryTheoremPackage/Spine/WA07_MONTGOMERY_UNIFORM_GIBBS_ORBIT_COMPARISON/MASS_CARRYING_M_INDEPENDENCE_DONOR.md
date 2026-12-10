# WA07-F — mass-carrying M-independence donor

Status: B-Tier structured sufficient donor; not a literature closure.

## 1. Connection with classical m-independence

Best--Trudgian study finite integer relations among zeta-zero ordinates and
certify very large finite m-independence ranges for the first several hundred
zeros. Their paper also emphasizes that no nontrivial rational relation among
zeta-zero ordinates is presently known.

The WA07 sparse face normal form can use exactly this type of finite relation
control, but only on a selected mass-carrying subset.

## 2. Selected active subset

For one face height T choose a finite subset

  S_T subset {0<gamma<=T}

and one integer budget M>=1.

Set the sparse Chen budget

  B_gamma=M  for gamma in S_T,
  B_gamma=0  otherwise.

Then only ordinates in S_T enter the relation box.

## 3. Sufficient arithmetic conditions

A convenient sufficient donor is:

  (a) omitted face mass is small:

      sum_(gamma notin S_T) w_gamma
        = o((log T)^2)

      at the selected cofinal heights;

  (b) S_T is M-independent:

      sum_(gamma in S_T) k_gamma gamma=0,
      |k_gamma|<=M

      implies every k_gamma=0;

  (c) the finite nonzero-form gap

      Delta_T
        := min{|sum k_gamma gamma|:
               0<max|k_gamma|<=M}

      satisfies

      Y_face(T) * Delta_T -> infinity

along the selected heights.

For fixed M, condition (b) makes Delta_T positive automatically for each
finite selected set. Gonek--Montgomery Theorem 5.1 then localizes with loss
proportional to 1/[Y_face Delta_T], with no M^|S_T| entropy factor.

## 4. Consequence

Under (a)--(c),

  approximation loss:
    omitted mass + O(M^(-2)) retained mass;

  retained Fourier approximation:
    O(M^(-2)) times retained mass;

  localization:
    O(1/[Y_face Delta_T]) times retained mass.

Choosing M sufficiently large for the requested defect gives

  CanonicalFaceCoreSparseScalarCostLaw.

Hence

  mass-carrying M-independent subset donor
    -> sparse scalar face law
    -> cofinal positive-face recurrence
    -> WA02 and WA03.

## 5. Relation to Best--Trudgian

Best--Trudgian's finite computations demonstrate that this type of bounded
relation condition is numerically realistic: for the first n zeros they give
very large certified m-independence bounds, including n up to 500.

Those finite certificates do NOT supply the cofinal mass condition (a), nor
the asymptotic gap condition (c). Therefore they are calibration/evidence only,
not a provider of WA07.

## 6. Why this is weaker than full LI

Full LI asks for rational independence of every positive zero ordinate.

The present donor asks only for:

  * one selected finite subset at each chosen height;
  * one finite coefficient budget depending on requested accuracy;
  * enough selected reciprocal-zero mass;
  * a gap only large enough that Y_face Delta_T tends to infinity.

For this bounded-independent donor there is no exponential-in-cardinality
localization penalty.

It is therefore much closer to the Anderson--Stark / Best--Trudgian finite
independence framework than to the full Linear Independence Conjecture.

## 7. Evidence boundary

No asymptotic theorem presently provides such mass-carrying independent
subsets for the actual zeta-zero sequence. This remains a structured donor
for the sparse WA07 face research leaf.
