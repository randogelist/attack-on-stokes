# WA07 positive-face donor from effective linear independence

Status: B-Tier conditional literature calibration. ELI remains unproved.

## 1. Lamzouri MGF theorem

Lamzouri, arXiv:2311.04860v2, Proposition 3.1, assumes Effective Linear Independence and proves that for a zero sum

  F(t,T)=sum_(0<gamma<=T) |r_gamma| cos(gamma t+beta_gamma),

the block moment generating function on [1,X] is close to the corresponding independent random model whenever

  T <= (log X)^(1-epsilon)

for fixed epsilon>0, over a substantial real tilt range.

The independent model MGF is the product of modified Bessel I0 factors.

For the prime-number-theorem coefficients 1/gamma, Lamzouri verifies the relevant assumptions with A=2 and obtains the sharp lower Montgomery inequalities under ELI.

## 2. Exact match to the WA07 slack schedule

Fix the WA07 face slack r and put

  delta_r = 1/(r+1),
  log X = T^(1+delta_r).

Choose any fixed epsilon_r satisfying

  0 < epsilon_r < delta_r/(1+delta_r).

Then

  (1+delta_r)(1-epsilon_r) > 1,

hence for all T>1,

  T < (log X)^(1-epsilon_r).

Therefore each fixed WA07 face-slack regime lies inside Lamzouri's effective-LI MGF window after T is sufficiently large.

This is exactly why the WA07 threshold is allowed to depend on the fixed slack r.

## 2A. Tilt-range match

For the PNT reciprocal-zero sequence Lamzouri has A=2, so Proposition 3.1
allows

  |s| <= c0 * T/log T.

The canonical WA07 face tilt is now

  lambda_T = T/(1+log T),

which lies on exactly this scale (up to the fixed constant c0; a harmless
fixed factor can be included in the canonical tilt when making the literal
donor adapter).

This corrects the earlier draft tilt T log T, which was unnecessarily strong
and outside the ELI MGF theorem's range.

## 3. Coefficient match

The canonical WA07 positive face uses Fejer weights

  2 m_gamma (1-gamma/T)/gamma

on distinct ordinates, with analytic multiplicity m_gamma absorbed into the one phase coefficient.

Lamzouri's proof handles general coefficient sequences under Assumption 1 and then specializes the PNT to reciprocal-zero coefficients. The project's Fejer smoothing is the same standard low-zero localization mechanism; a literal formal donor still requires matching normalization, multiplicity convention, and the exact taper.

The literature theorem is therefore a donor route, not a definitionally identical Lean theorem.

## 3A. Coefficient budget is genuinely growing

Lamzouri explicitly notes after Theorem 1.2 that his proof uses ELI with
integer coefficients up to the full zero count N(T).  Restricting the
coefficients to a fixed bounded set would only control bounded moments and is
not enough for his method to reach the sharp Montgomery lower constant.

Therefore the active literal donor is not a bounded-coefficient weakening.
The exact source endpoint is

  CanonicalEffectiveLI

in FaceEffectiveLI_uncompiled.lean, with

  |k_gamma| <= criticalZeroCoordinateCount(T).

The stronger Lang--Waldschmidt-scale variant is recorded separately and is not
silently substituted.

FaceSlackArithmetic_uncompiled.lean fixes the slack-dependent Lamzouri
epsilon exactly as

  epsilon_r = 1/[2(r+2)]

and proves

  faceTimeExponent(r)*(1-epsilon_r) > 1.

The remaining literature-port obligation is

  EffectiveLIToFaceMGF:
    CanonicalEffectiveLI
      -> forall r, FaceMGFComparisonAt(r).

This is internal bridge work, not an additional Montgomery root.

## 4. Consequence for WA07 work

Conditional on a literal ELI adapter, the positive-face sector is no longer the main new research difficulty:

  ELI
    -> fixed-slack independent-Bessel MGF comparison
    -> CanonicalPositiveFacePressureLaw
    -> WA05
    -> WA02 and, by cubic transfer, WA03.

The unresolved novel sector remains the high-shell upper comparison / critical signed moment law.

## 5. Why this does not prove WA07 from ELI

Lamzouri's MGF comparison is deliberately restricted to small zeros. It does not control the moving high-zero shells required for the uniform Montgomery upper envelope.

The project's Li_87 crowding calculation shows that absolute near-relation control at the critical high-shell moment order is impossible. A signed cancellation theorem is still needed there.

Ng, arXiv:2505.11295, Section 8, likewise treats the matching upper Montgomery inequality as unresolved in the ELI context.

Thus:

  ELI -> WA07 face sector,

but no current theorem supplies

  ELI -> WA07 upper sector.

## 6. Practical priority

For proof construction, prioritize

  WA07-H = CriticalHighShellMomentLaw / Bessel-Gram upper zero loss.

The face sector should be formalized afterward by porting the ELI MGF argument or by an independent project donor.
