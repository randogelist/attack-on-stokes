# Zeta(7) small-circle specialization (conditional)

Status: PREPARED_SOURCE, not compiled. Original native work pass at
2ee776e74c45f7ac65e15591e3def12dedebbdbd is retained, with unchanged
OddZetaConditional.lean. New module:
`OddZetaConditional.Zeta7SmallCircle`.

## Frozen numerical choices

- k=3, actual value `oddZeta 3 = Re(riemannZeta(7))`.
- n_m=2^m, h_m=floor(sqrt(m))!, controlled prime
  n_m^12 < p_m < 2 n_m^12, alpha_m=a_m/p_m from the same PhaseData 3.
- delta=1/400, exponent 1-delta=399/400.
- radius rho=1/500, positive margin delta-rho=1/2000.
- Jensen rate for log(1+sqrt(E_m))/m = 24*rho*log(2)/pi.

No finite irrationality measure for zeta(7) is assumed. The calibration
for zeta(3), zeta(5) provides motivation for these choices, not a proof
of the new minor-arc saving. A merely finite conventional irrationality
exponent is not a nonzero rational approximation lower bound.

## New arithmetic obligation

`AHVRPNT_ZETA7_POSITIVE_MINOR_ARC_SAVING P` is the exact cofinal
condition: for every eps>0 and N, there is m>=N with, uniformly over
integer cutoffs 2<=X<=p_m^2,
  |sum_(ell<=X) Lambda(ell)e(alpha_m ell)|
    <= exp(eps*m) X^(399/400) log^4(2X).
The natural integer cutoff and inclusive sum are literal Lean
definitions (including the harmless zero von Mangoldt coefficient).
The exp(eps*m) representation is equivalent to the p_m^o(1) scale
for this quantified cofinal statement, since log(p_m)=12m log(2)+O(1).
The index m is shared across all X, not independently selected for X.
No new axiom supplies the admission.

## Analytic providers and paper argument

Use the existing `PhaseData 3` (O1) and `CircleRealization P` (O2),
which can be instantiated from the opt-in soft-groundwork layer once
that layer is checked. These are explicit arguments in this module.

For fixed 0<rho<delta, define S_m(X) as above, c_m=-1/(p_m-1),
P_m(X)=S_m(X)-c_m X. Partial summation gives the regularized identity
  R_m(s)=c_m+s integral_1^infty P_m(X) X^(-s-1) dX.
Under GRH, uniform characterwise prime-sum estimates and the Gauss
coefficient L1 bound give |P_m(X)| <= C sqrt(p_m X) log^2(2p_m X).
For the portion up to p_m^2, extend the finite sum by floor(X);
the minor-arc majorant is nondecreasing there up to harmless constants.
The bound is C_rho B for the minor-arc term, since
  integral_2^infty X^(-1-(delta-rho)) log^4(2X) dX < infinity.
The principal correction contributes O(p_m^(-1+2rho)).
The tail from p_m^2 contributes O(p_m^(-1/2+2rho) log^2(2p_m)).
Both are bounded, since rho<delta<1/4. The integral on [1,2]
and c_m are harmless, and B>=1 absorbs all fixed constants.
Thus the pointwise bound is <=K_rho B, with K_rho independent of m.
Analyticity of the actual regularized resolvent gives angular
integrability. These facts are recorded as `MellinPointwiseInput`,
not proved by Lean here. They are the B-Tier analytic transfer to
be formalized; no historical principal endpoint automatically
supplies them.

The separate `JensenInputAt P C rho` expresses the previously derived
near-principal obstruction at the NEW radius:
  liminf_m log(1+sqrt(E_m(rho)))/m >= 24 rho log(2)/pi.
The original radius-1/4 Jensen assumption does not imply this by
monotonicity and is deliberately not reused as a proof.

## Lean receiving chain

The source proves (subject to native checking):

1. `circleNorm_le_of_pointwise`: normalized L2 norm <= a pointwise
   bound, via integral monotonicity on [0,2pi].
2. `minorArc_to_smallCircle`: pointwise Mellin input and cofinal saving
   imply cofinal subexponential circle norm (absorb the fixed constant).
3. `ZETA7_MINOR_ARC_TO_RADIUS_PROFILE`: if the Mellin provider holds
   for every fixed radius in (0,1/400), all those radii are admitted.
   This interval statement entails the corresponding rho_* >=1/400
   on paper. The supremum itself is not separately formalized.
4. `ZETA7_MINOR_ARC_TO_O4`: construct a scalar one-cell HVR packet at
   radius 1/500; its zeroth-cell norm is the exact circle norm and its
   variation is cofinally subexponential. This new packet contract is
   not an identification with a historical donor's cells.
5. `AHVRPNT_ZETA7_IRRATIONALITY_FROM_MINOR_ARC_SAVING`: combine with the
   new-radius Jensen obstruction and the existing factorial clearing
   theorem, proving Irrational (oddZeta 3) under the explicit inputs.

## Status / operational binding

- Original phase and circle interfaces: previously assembled with
  visible soft assumptions, not unconditional results.
- New minor-arc bound: OPEN_RESEARCH.
- New Mellin and Jensen providers: paper-derived analytic candidates,
  explicit theorem parameters, not natively formalized here.
- New receiver and packet: PREPARED_SOURCE, not yet native checked.
- No new global research axioms or sorry declarations.
- Package attack-on-zeta; target +OddZetaConditional.Zeta7SmallCircle:leanArts;
  existing Lean 4.33.0 / pinned Mathlib unchanged.
- No new worker assignment for this module; no Test request submitted.
- No local Lean, Lake, kernel audit, hashing, goal/pin change, or
  evidence promotion. A future native work pass remains conditional.

Independent paper-level check: the same minor-arc saving actually also
permits a direct contradiction using only the ordinary PNT, without the
circle. If x is rational, the phase is p^(-1+o(1)) from an integer;
at X=n_m=2^m all summands have phases tending uniformly to 1, hence
Re S_m(X)=(1+o(1))psi(X)~X. On a cofinal row with eps<log(2)/400,
the saving gives S_m(n_m)=o(n_m). This direct argument is a potential
later formalization, not a theorem already implemented in this module.
