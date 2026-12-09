# APERY_ZETA_5

Branch: main. Local target: an independent Apéry-type linear-form proof of
irrationality of the actual real Riemann zeta value at 5. This is a new scoped
research package; it does not change the root project goal.

**Status:** B-Tier; mathematical derivation and conditional Lean source prepared.
No Lean/Lake/kernel execution, worker registration, native work receipt,
final certification, database admission or binary publication.

## Exact construction

R3_n(z) = product(j=1..n,(z-j)^2) / product(j=0..n,(z+j)^2).

The explicit operator multiplies R3_n by

  choose(2n,n)^2 product(j=1..n,(z-j)^2)
  / product(j=n+1..2n,(z+j)^2).

The output R5_n has quartic numerator zeros and only double poles. Its
third-derivative sum is A_n*zeta(5)-B_n, with explicit rational coefficients.
See [B-Tier.txt](B-Tier.txt) for the full derivation and evidence boundaries.

No Mo/Fauzan theorem, Hankel determinant, normalization, or odd-zeta
irrationality assumption is used. The output remains a degree-one certificate.

## Frozen root and work target

- Package: APERY_ZETA_5
- Lean library: AperyZeta5
- Exact native work target: +AperyZeta5:leanArts
- Conditional root: AperyZeta5.APERY_ZETA_5
- Primitive route: AperyZeta5.APERY_ZETA_5_of_primitive
- Unconditional target (open): Irrational (riemannZeta (5 : ℂ)).re

NativeMathlib433 is the existing repository-local dependency, shared with
attack-on-zeta-odd. Lean 4.33.0; foundation at the exact source checkout.
No new external dependencies or cache configuration are introduced.

## Provider graph

AZ01 kernel transformation
 -> AZ02 partial fractions / pole cancellation
 -> AZ03 derivative summation and exact zeta binding
 -> AZ04 contour envelope and Stirling rate
 -> AZ08 conditional receiver

AZ05 prime denominator exposure -> eventual nonvanishing -> AZ08

AZ06 primitive normalization identities -> AZ07 arithmetic savings -> AZ08

AZ07 is the outstanding mathematical bound. All provider proof terms,
including previously derived paper mathematics, require native elaboration;
the root is intentionally conditional. See [INDEX.json](INDEX.json).

Work-check submissions require a fresh exact source commit, package, target
and explicitly assigned E-backed WSL-Leaner worker under the existing
CI_WORKFLOW.md and ci/workflow.json. Publication of this source is not a
request to compile. No implicit worker assignment.
