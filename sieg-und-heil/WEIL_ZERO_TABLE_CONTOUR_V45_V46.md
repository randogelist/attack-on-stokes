# V45–V46 — Hardy sign changes, contour quadrature and integer count saturation

Status: B-Tier source candidates; all Lean files below are explicitly
`_uncompiled`. This is preparation and static readback, not native Lean
verification, a final certification, or proof of RH/TPC.

## 1. Local lower count from certified Hardy signs

V45 introduces a `HardyLineInterface` with three visible components:
- the real Hardy function (Z(t));
- continuity on the real line;
- the analytic correspondence (Z(t)=0\Rightarrow m_\xi(t)\ne0), where
  (m_\xi(t)) is the multiplicity of the completed principal function
  at the critical-line point.

For each proposed interval ([a_j,b_j]), endpoint approximations
(widehat Z(a_j),widehat Z(b_j)) have certified absolute errors
(epsilon_j^-,epsilon_j^+). The packet requires

    epsilon_j^- < Zhat(a_j)
    Zhat(b_j) < -epsilon_j^+.

These inequalities imply the true endpoint signs. Continuity and the
intermediate value theorem provide a zero in every interval. The packet
also requires strict separation (b_i<a_j) for (i<j), so the selected
roots are distinct. No simplicity assumption is needed: each root
contributes at least one unit of divisor multiplicity.

The resulting endpoint is

    SIGN_CHANGES_LE_ACTUAL_ZERO_COUNT.

The analytic identity connecting the Hardy function to the completed
zeta divisor remains an explicit input; V45 does not prove that identity.

## 2. Numerical contour quadrature

V45 parameterizes each directed rectangle side on ([-1,1]), with the
imaginary part of the logarithmic-derivative integrand as a real function.
For a segment (z(u)), suppose certified lower/upper bounds hold:

    |Xi(z(u))| >= mu > 0
    |Xi'(z(u))| <= A
    |Xi''(z(u))| <= B.

The quotient derivative is

    d/du (Xi'(z(u))/Xi(z(u)))
      = z'(u) * (Xi''/Xi - (Xi'/Xi)^2).

With (z'(u)=(b-a)/2), the real scalar line integrand has the
conservative Lipschitz constant

    L = |b-a|^2/4 * (B/mu + A^2/mu^2).

For (J) composite midpoint cells and a uniform node-evaluation error
(eta), the V43 midpoint receiver gives

    |I_segment - I_midpoint| <= L/J + 2 eta.

The four segment errors add. Dividing by (2\pi) gives the real
argument-count error. The exact counterclockwise orientation and
normalization are a named field of `RectangleQuadrature`; no silent
sign convention is used.

The derivative bounds, boundary zero-free lower bounds (mu), and
certified node evaluations remain the numerical analytic obligations.
The source module does not construct them.

## 3. Integer-valued argument-principle count

V46 adds `FiniteArgumentPrincipleCertificate`. Given finite support of
the exact analytic divisor in the closed rectangle, the argument-principle
HasSum identity is rewritten as a finite sum of natural-valued analytic
orders. The contour count is therefore exactly a natural number.

The finite-support field is itself an analytic obligation: it must be
derived from isolated zeros, compactness of the rectangle, and nonvanishing
on the boundary. It is not inferred merely from a numerical list.

If the numerical upper endpoint is strictly below (N+1), integrality
forces the actual enclosed divisor count to be at most (N):

    approximateCount + countRadius < N+1
      -> enclosedZeroCount <= N.

At the same time, (N) disjoint Hardy sign changes give at least (N)
critical-line zeros counted with multiplicity. Since the critical-line
count cannot exceed the full contour count, the two counts saturate.

V46's strongest receiver is

    NUMERICAL_CONTOUR_AND_HARDY_SIGNS_GIVE_COMPLETE_WINDOW.

It takes an explicit finite interval-count bound (P.count <= M+1),
a finite divisor support certificate, the argument principle, and the
four-segment numerical error package. It concludes the V42
`CompleteZeroWindow` required to replace the infinite Weil statistic
by its finite zero sum.

## 4. Evidence boundary

These modules prepare a complete zero-table receiver architecture but do
not yet instantiate it numerically. Outstanding inputs include:
- the exact Hardy (Z)-to-(\Xi) zero correspondence;
- certified endpoint signs and their evaluation errors;
- zero-free boundary margins and bounds for (\Xi,\Xi',\Xi'');
- finite support of the enclosed divisor;
- certified midpoint-node and contour-segment evaluations;
- an actual contour upper endpoint below the next integer.

Even a successful bounded-height zero table supplies only finite spectral
data. It does not imply the simultaneous positive twin-prime lower
certificates from V41, nor the Hardy–Littlewood pair asymptotic. The
two-point arithmetic frontier remains separate.

## 5. Source files

- `MasterPackage/WeilHardySignChangesV45_uncompiled.lean`
- `MasterPackage/WeilContourQuadratureV45_uncompiled.lean`
- `MasterPackage/WeilArgumentCountIntegralityV46_uncompiled.lean`

The branch is `main`. Compilation has not been submitted because this
batch has no explicit native worker assignment. Source publication does
not constitute a compiler pass.
