PCD Q123 SQUARE-LOOP CONVERGENCE LEAN v0.3.0

PURPOSE
Extend PCD_Q3_CONVERGENCE_LEAN_v0_2_3_FIX3 to integer q=1,2 using
the same seed -> planar calibration -> normalized fourth-power correction ->
exponential -> odds map construction. The original q=3 analytic definitions
and all nine q=3 decimal targets are preserved.

DOMAIN
q in {1,2,3}; integer d=3,...,11.
The new q=1,2 planar identities are also proved at d=2.
The unified Lean object is PCD.pSquareFamily d q.
Values outside the stated domain carry no certification.

NEW CLOSED FORM (q=1,2 ONLY)
  k_d = 81*(d-1)/(2*d-1)^4
  P(d,q) = q*2^(k_d/q) / (2*(d-1) + q*2^(k_d/q))

Lean evaluates the equivalent expression:
  vB12(d,q) = q/[2*(d-1)]
  tRatio12(d) = 3/(2*d-1)
  deltaPlanar12(q) = log(2)/q
  deltaSquare12(d,q) = (d-1)*deltaPlanar12(q)*tRatio12(d)^4
  pSquare12(d,q) = vB12*exp(deltaSquare12)/(1+vB12*exp(deltaSquare12)).
For exactly q=1,2, log(2)/q = log(2/sqrt(q)); no assertion extends
this specialized identity to other q.

COMMON METHOD
The full derivation and source references are in DERIVATION.txt.
The q=1,2 seed is the continuous-transition Bethe seed. The q=3 seed
is the original coexistence expression. Each uses its own exact planar
odds correction, then the original (d-1)*(t(d)/t(2))^4 transport rule.
No measured threshold or fitted critical exponent is an input.
The transport rule remains the inherited analytic approximation model.

EIGHT-DECIMAL MODEL TABLE
d        q=1           q=2           q=3
3        0.23029777    0.35358557    0.42473310
4        0.15166422    0.25663424    0.32233576
5        0.11453707    0.20275242    0.26065061
6        0.09250619    0.16800244    0.21906526
7        0.07776476    0.14358079    0.18902489
8        0.06715134    0.12542517    0.16627150
9        0.05912197    0.11137696    0.14842644
10       0.05282525    0.10017462    0.13405008
11       0.04775014    0.09102846    0.12221782

These are nearest-rounding claims for the defined formulas. They are not
claims that the physical lattice thresholds have these eight decimals.
In particular the q=1,d=3 value produced by this method is 0.23029777.
It does not reproduce the earlier FAST estimate, which used a different
susceptibility-series/Padé construction.

MAIN NEW STATEMENTS
PCD.Q123_SQUARELOOP_8DIGIT_CERTIFIED
  For 3<=d<=11 and 1<=q<=3, the combined model rounds to squareDisplay8 d q.

PCD.Q123_MODEL_CONVERGENT_ENCLOSURES
  Both Taylor enclosure sequences contain and converge to the combined
  model value, and their width tends to zero on the full 27-row grid.

PCD.Q12_MODEL_CONVERGENT_ENCLOSURES
  The same statement specialized to the 18 new q=1,2 rows.

PCD.q12_taylor_width_le_factorialError
  0 <= upper_n - lower_n <= 2/(n+1)! for the new q=1,2 rows.

PCD.q12_taylor_lower_monotone
  Increasing Taylor degree does not decrease the lower enclosure.

PCD.q12_planar_anchor_one / PCD.q12_planar_anchor_two
  P(2,1)=1/2 and P(2,2)=sqrt(2)/(1+sqrt(2)).

PCD.q12_t_coordinate / PCD.q12_t_ratio
  The simplified t-coordinate and normalization equal the seed expressions.

PCD.q12_target_interval_of_identification_and_tail
  An independently identified target inherits the model enclosure expanded
  by radius/4 if its logarithmic correction error is at most radius.

PCD.q12_target_converges_of_identification_and_vanishing_tail
  Identification plus an actual vanishing correction remainder implies
  convergence to the supplied target.

The existing q=3, generic input-refinement, exponential, odds-map, and
logistic correction-transfer theorems remain available.

CONVERGENCE CONSTRUCTION
For 0<=t<=1:
  S_n(t) = sum_{k=0}^n t^k/k!
  R_n(t) = 2*t^(n+1)/(n+1)!
  S_n(t) <= exp(t) <= S_n(t)+R_n(t)
  0<=R_n(t)<=2/(n+1)! -> 0.
Use v=vB12(d,q), t=deltaSquare12(d,q), and the increasing map z/(1+z).
The log(2) certificate and all new finite Taylor comparisons reduce to
exact rational arithmetic in Lean. Decimal evaluation is not a proof input.

RUN ON NATIVE WINDOWS
Extract the archive and run run.cmd from CMD. It uses the established
Lean 4.33.0 Windows compiler and the existing Mathlib cache at:
  %USERPROFILE%\lean-native\awpi_phi_rh_lean_sieved_v0_1_1
The original version, platform, commit checks and warning-as-error setting
are retained. Only this packet's _lean_out is removed on startup.
No downloads, Lake, Python, PowerShell, or WSL are used by run.cmd.
The packet imports the official modules listed in PCD/Prelude.lean and
Mathlib.Analysis.Calculus.Deriv.Inv for the quotient derivative;
no umbrella import Mathlib is needed in Lean source.

VALIDATION
See SOURCE_REVIEW.txt for the actual validation record.
EXPECTED_OUTPUT.txt is a success checklist, never a recorded run.
Main.lean prints the important theorem types and dependency reports.

PHYSICAL IDENTIFICATION FRONTIER
No infinite-lattice FK threshold is defined or identified in this packet.
The correction identity, all-orders correction sequence, and physical tail
bound remain independent inputs of the transfer theorems.
Taylor degree improves evaluation of the same analytic model; it does not
add higher lattice corrections. Model convergence is fully separate from
convergence of a physical correction hierarchy.
