# WA07-H — 2026 literature boundary for the exact upper Dini leaf

Status: literature calibration / anti-inference.
Date checked: 2026-12-10.

## 1. Active project target

The preferred upstream upper research statement is

  CriticalHighShellCanonicalDiniRatioLaw,

equivalently the exact positive-part centered-pair Dini law.

A useful structured sufficient donor is

  CanonicalCriticalZeroPairSumRigid
  + CriticalHighShellNonzeroMixingDiniLaw.

The first component is purely qualitative exact-relation rigidity. The second
is the genuinely quantitative oscillatory mixing problem.

## 2. Restricted n-level correlations do not match the statistic

Rudnick--Sarnak type n-level correlation theorems use translation-invariant
test functions with rapid decay in all transverse directions and restricted
Fourier support (classically sum |xi_j|<1; support extensions remain limited).

The WA07 pair-sum statistic localizes only

  gamma_1+gamma_2-gamma_3-gamma_4

and leaves two transverse directions unrestricted. Its unsigned additive
energy is therefore much larger than a local four-level statistic.

Consequently restricted four-level/GUE correlation is not a substitute for
the WA07 Dini law.

Reference calibration:
  Rudnick--Sarnak n-level correlation, as summarized in
  V. Kargin, Statistical properties of zeta functions' zeros,
  Probability Surveys 11 (2014), Theorem 2.20.

## 3. 2026 quantitative Gowers results

J. Teravainen, arXiv:2610.03707, proves quantitative Gowers uniformity for
von Mangoldt minus a corrected model on all intervals of length

  H >= X^(5/8+epsilon),

with quasipolynomial savings.

Matomaki--Pandey--Pliego--Teravainen--Wang, arXiv:2610.09567, improve the
all-interval length exponent to

  H >= X^(3/5+epsilon).

These are major interval-range advances, but they do not directly supply the
WA07 centered-fourth fluctuation scale. A generalized-von-Neumann estimate
which pays the full four-shift configuration volume remains polynomially too
large near ell~sqrt(X).

Therefore any Gowers route must first preserve exact model/Wick subtraction
and the signed multi-shift aggregate.

## 4. Gafni--Tao zero additive energy

A. Gafni and T. Tao, arXiv:2505.24017, Lemma 2.4, give an L4 bound for the
explicit-formula zero sum in terms of zero additive energy. Under RH their
zero-density/additive-energy exponents reach the correct polynomial
X*ell scale for the relevant short-interval fourth moment.

The proof uses absolute-value/Schur majorization of the four-zero relation
cloud. It therefore loses the translated center phase which defines the
connected signed remainder.

Thus this result calibrates the polynomial scale but does not supply the
negative logarithmic/Dini cancellation required by WA07.

## 5. Montgomery--Soundararajan fourth moments

Montgomery--Soundararajan predict Gaussian moments for prime errors in short
intervals. de la Breteche--Fiorilli (arXiv:2009.05760) prove lower bounds
consistent with that conjecture, including under RH for all X in their
weighted setting, but not the needed uniform upper fourth-cumulant bound.

Hence the natural prime-side donor remains genuinely open:

  positive connected fourth cumulant at the moving transition scale,

or, at the exact receiver threshold, its Dini aggregate analogue.

## 6. 2026 zeta'/zeta convolution work

Baluyot--Conrey--Irfan--Snaith, arXiv:2611.05000, relate mean squares of long
truncations of (zeta'/zeta)^k to short-interval variances of Lambda^{*k},
conditionally on shifted-moment conjectures. This is structurally relevant
to higher logarithmic-derivative correlations but does not provide the
actual Lambda connected-fourth WA07 estimate.

## 7. Current conclusion

No checked 2026 theorem closes either

  CriticalHighShellCanonicalDiniRatioLaw

or its structured residual

  CriticalHighShellNonzeroMixingDiniLaw.

The literature currently supports the project's classification:

  exact collisions -> qualitative additive-relation issue;
  nonzero mixing   -> genuinely open signed mesoscopic correlation issue.

No Montgomery closure or evidence promotion follows from this calibration.
