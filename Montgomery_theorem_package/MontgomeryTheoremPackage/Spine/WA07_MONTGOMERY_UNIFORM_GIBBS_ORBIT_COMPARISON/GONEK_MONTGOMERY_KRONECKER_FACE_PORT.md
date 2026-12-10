# WA07-F — Gonek--Montgomery quantitative Kronecker port

Status: B-Tier literature-port derivation.

## 1. Quantitative theorem

Gonek--Montgomery's quantitative Kronecker theorem uses, for target
coordinate tolerances eps_j in (0,1/2), the coefficient cutoffs

  M_j = ceil(eps_j^(-1) log(N/eps_j)).

If every nonzero integer vector with |m_j|<=M_j has

  |sum_j m_j lambda_j| >= delta > 0,

then for every starting point X there is a t in

  [X, X + 4/delta]

simultaneously approximating all target phases to the prescribed eps_j.

Maksimova (Indagationes Math. 36 (2025), 729--734) gives an improved
quantitative Kronecker theorem and explicitly recalls this Gonek--Montgomery
form. The older theorem is already sufficient for WA07.

## 2. WA07 normalization

Set

  lambda_gamma = gamma/(2*pi)

and target phase

  alpha_gamma = 3/4 mod 1.

Then

  lambda_gamma t near 3/4 mod 1

is exactly

  gamma t near 3*pi/2 mod 2*pi,

equivalently the positive Montgomery sine face sin(gamma t) near -1.

If the unscaled zero-ordinate gap is

  G = min |sum k_gamma gamma|,

then the normalized Kronecker gap is

  delta = G/(2*pi),

so the required interval length is at most

  8*pi/G.

## 3. Exact coefficient budget

The source defines

  faceKroneckerCoefficientBudget(eta,T)
    = ceil(eta^(-1) log((N(T)+2)/eta)).

The harmless N+2 makes the logarithm positive and dominates the literal
Gonek--Montgomery cutoff.

For every fixed eta this is only

  O_eta(log N(T)),

not sqrt(N(T)) and certainly not the full N(T) coefficient range of
Lamzouri ELI.

## 4. Critical-time fit

For face slack r, WA07 uses

  Y_r(T)=exp(T^(1+1/(r+1))).

The logarithmic small-divisor donor asks for

  G >= C exp(-T^(1+epsilon_r)),

where

  epsilon_r = 1/[2(r+2)].

Since

  1+epsilon_r < 1+1/(r+1),

we have eventually

  (8*pi/C) exp(T^(1+epsilon_r))
    < exp(T^(1+1/(r+1))) + 2.

Thus the quantitative Kronecker hit lies inside the literal WA07 block

  [Y_r(T)-1, 2Y_r(T)+1].

## 5. Phase geometry

`FacePhaseGeometry_uncompiled.lean` proves the deterministic estimate

  D_T^+(t) <= delta_angle^2/2 * A_T

whenever every phase is within delta_angle of -pi/2 modulo 2*pi.

`FaceMassUpper_uncompiled.lean` reduces

  A_T << (1+|log T|)^2

to the classical reciprocal-zero mass asymptotic.

For any requested defect epsilon, choose a fixed Kronecker phase tolerance
eta>0 small enough that

  ((2*pi*eta)^2/2) * C_mass <= epsilon.

Then the Kronecker hit gives

  D_T^+(t) <= epsilon (1+|log T|)^2.

This is exactly the retained WA05 phase witness.

## 6. Source chain

  CanonicalFaceKroneckerLogarithmicLI
    + QuantitativeKroneckerFacePort
    + KroneckerGapFitsFaceBlock
    + PositiveFaceMassUpper
    + FaceToleranceChoice
    -> positive-face recurrence witness
    -> WA05
    -> WA02
    -> cubic sign transfer
    -> WA03.

The first source-level assembly theorem is

  kroneckerLogarithmicLI_to_positiveFaceRecurrence.

## 7. Strength comparison

Current face donor hierarchy:

  Lamzouri CanonicalEffectiveLI            [strongest]
    -> sqrt(N)-scale finite LI
    -> slack finite-scale LI
    -> entropy-limited LI
    -> logarithmic Kronecker LI             [narrowest current donor].

The direct Kronecker route therefore removes the need to prove a full MGF
comparison and substantially weakens the required coefficient range.

## 8. Evidence boundary

The quantitative Kronecker theorem is classical literature. The zero-ordinate
small-divisor lower bound remains conjectural. No unconditional WA07 or
Montgomery proof is claimed.
