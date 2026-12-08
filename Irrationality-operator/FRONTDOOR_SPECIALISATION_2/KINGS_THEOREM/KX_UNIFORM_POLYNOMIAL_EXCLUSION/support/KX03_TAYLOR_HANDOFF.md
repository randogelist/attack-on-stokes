# KX05 → KX03: Taylor remainder support

Scope: KX05-owned independent support, not a change to the frozen KX03
contract or any sibling implementation. New source is PREPARED_UNCOMPILED.
The existing KX05 standalone target and request remain unchanged.

## 1. Exact coordinate estimate

Put q_j = denom b (j+1), w = weight b 1 (j+1), delta = d(j)-c(j),
and s = |delta|/q_j. For a first difference, |delta| >= 1.
The KX03 signed-difference and relative-tail source providers already
give the split at j and the upper tail bound C/(6 q_j). Taking the
finitely supported vector single i 1 and C = dirichletLBound yields

    |L_i(d)-L_i(c)| <= (7/6) * dirichletLBound * s.

The same constant works for every i, independently of P and c. The
singleton coefficient uses the existing uniform AX03 value majorant,
not an interior-parameter weight or the nonzero-coefficient asymptotic.

See CoordinateIncrement_uncompiled.lean, kx05_support_coordinate_increment.

## 2. Local finite-polynomial fact

Fix a polynomial P and its base readout z. Restrict to the finite
variable set S of P. Expand every monomial by the binomial theorem in
z+h. The constant term is P(z); the homogeneous degree-one part is
sum_i (pderiv i P)(z) h_i. This agrees with linearDelta of the actual
finitely supported polynomialGradient. The remaining finite sum has
only powers of total degree >= 2. Write it as sum_alpha B_alpha h^alpha.
If every |h_i| <= rho <= 1, each remaining monomial is bounded by
|B_alpha| rho^2. Choose C = 1 + sum_alpha |B_alpha|.

Therefore the exact finite polynomial statement is
KX05SupportLocalPolynomialQuadratic. Its paper derivation is above;
a Lean proof body for this fact is still required. One can formalize
it by translation of MvPolynomial and the finite monomial expansion,
or by induction on its constructors with the product rule and a
uniform bound on evaluation in the unit coordinate cube.

## 3. Exact scale conversion

Let D = 1 + (7/6) dirichletLBound > 0. MaximalDigitGrowth at N=1
makes D*s <= 1 at all late digits. The coordinate bound lets us take
rho = D*s in the local polynomial estimate. This gives
|R| <= (C*D^2) s^2.

For any a>0, N>=1 put p=N^(2(j+1)). The growth contract gives
s*p < a/(C*D^2) uniformly in all sufficiently late first differences,
because s <= variableTerm b (alphabet b 1) j. Since s>0,

    (C*D^2) s^2 < a*s/p.

This is precisely dominanceScale a N j c d. It proves the exact
PolynomialTaylorSmall contract given the finite-polynomial fact and
the existing summability/growth providers.

See TaylorDigitBridge_uncompiled.lean,
kx05_support_taylor_of_local_quadratic.

## 4. Integration

The KX03 worker can import the support candidate without changing its
public endpoint, or copy the derivation into its own provider.
The support file introduces no research axiom declarations or sorry.
The new helper proof bodies are not yet native-verified. The
KX05 standalone build is independent of these files and is not
resubmitted. No upstream mathematical closure or final certification
is asserted.
