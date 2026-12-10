# WA07-F — weighted compatible Chen derivation

Status: B-Tier theorem-port derivation.

## 1. Literature statements that are directly supported

Chen's 2000 quantitative Kronecker theorem has an extended form allowing
integer linear dependencies when the target phases satisfy the corresponding
relations. A later explicit special-case statement (Karimov, Theorem 4.3.5,
citing Chen Theorem 1) gives localization in every interval with a finite
coefficient budget and a Lambda(M) small-divisor term.

Gonek--Montgomery, Theorem 5.1, gives the localized weighted l2 form for
linearly independent frequencies:

  sum_n w_n ||lambda_n t-alpha_n||^2
    <= (pi^2/16) sum_n w_n/M_n^2
       + (1/(2 T delta)) sum_n w_n.

They explicitly note that Chen obtained an extended dependent result, while
their exposition restricts to independence for clarity.

Therefore the exact WA07 source port should NOT be described as a verbatim
single theorem from Gonek--Montgomery.

## 2. Why the weights are theoremic in Chen's proof

Chen's proof constructs the same nonnegative product trigonometric localizer

  W(t)=product_n T_n(lambda_n t-alpha_n).

The phase-error observable is inserted only after W is fixed. In the
Gonek--Montgomery presentation it is

  F(t)=sum_n w_n (1+cos(2pi(lambda_n t-alpha_n))).

Every appearance of the coordinate index n in the F*W calculation is linear.
Consequently positive weights w_n pass through the proof by linearity; they
do not alter the frequency support or the bounded integer relation box.

The first error term becomes

  sum_n w_n sin^2(pi/[2(M_n+1)])

up to the explicit trigonometric constant.

The localization term becomes the same total weight multiplied by the
finite-mode localization loss.

Thus the weighted extension is a proof-level specialization, not a new
Diophantine hypothesis.

## 3. Exact relations

When a bounded integer mode m has m.lambda=0, target compatibility requires

  m.alpha in Z.

Hence its target phase factor is

  exp(-2pi i m.alpha)=1.

These zero-frequency terms are therefore compatible rather than oscillatory
obstructions. Chen's extended argument retains them in the constant-frequency
part of the localizer.

Only bounded modes with nonzero linear form require a positive gap.

This is exactly the source interface

  FaceCoreQuarterCompatible
  + FaceCoreModeWithinFixedBudget
  + nonzero-form gap.

## 4. WA07 phase-defect normalization

For the quarter-phase target, let

  d_gamma(t)=|| gamma t/(2pi)-3/4 ||.

Then

  1+sin(gamma t)
    = 1-cos(2pi d_gamma(t))
    <= 2 pi^2 d_gamma(t)^2.

Multiplying Chen's weighted l2 estimate by 2 pi^2 gives the WA07 weighted
positive-face defect.

For common finite budget M, the finite approximation term may be written

  faceChenFixedBudgetError(M) * faceCoreMass,

where

  faceChenFixedBudgetError(M)
    = (pi^2/2) sin^2(pi/[2(M+1)]).

This is asymptotic to pi^4/(8 M^2), matching

  2 pi^2 * (pi^2/(16 M^2)).

## 5. Localization normalization

The WA07 source rescales the actual zero ordinates by a small factor sigma
so every bounded mode lies inside the nearest-integer fundamental interval.
Under

  lambda_gamma = sigma gamma/(2pi),

an original interval of length L becomes L/sigma, while an original nonzero
linear-form gap g becomes sigma g/(2pi). Their product is

  (L/sigma) * (sigma g/(2pi)) = L g/(2pi).

So the artificial rescaling cancels from the localization loss.

After the phase-defect factor 2 pi^2 is inserted, the source's conservative
localization coefficient pi^3/2 is consistent with the dependent localized
Chen bound used by the receiver.

## 6. Correct classification

The project endpoint

  QuantitativeChenFaceCoreCompatiblePort

should be classified as:

  THEOREM-PORT / PROOF RECONSTRUCTION TARGET,

not as an additional WA07 arithmetic research conjecture, and not as a
verbatim quotation of one displayed theorem in Gonek--Montgomery.

Its mathematical ingredients are published:

  * Chen: quantitative extended Kronecker with compatible dependencies;
  * Chen/localized special case: finite-budget localization;
  * Gonek--Montgomery: weighted l2 insertion and localized exposition;
  * elementary phase-defect conversion and WA07 rescaling.

The remaining work is to reconstruct this combined proof literally in Lean.

## 7. Evidence boundary

This document does not claim the Lean theorem-port is compiled. It corrects
the provenance/classification of the port and isolates the actual arithmetic
research input from the theoremic Kronecker machinery.
