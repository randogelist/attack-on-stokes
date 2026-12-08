# Royal Court formal construction — first source batch

All new Lean source is PREPARED_UNCOMPILED. No work-pass or A-Tier promotion.
The frozen TARGET.md is unchanged; the formal proposition is
KINGS_CARDINAL_SPECTRUM_TARGET, assembled by KINGS_CARDINAL_SPECTRUM_THEOREM_of_providers.

CS01: actual KX04 term, full-code restriction, prefix uniqueness, compact
coding homeomorphism, uniform coordinate continuity and real polynomial fibers.
CS02: countable-to-one cardinality lemma, generated-field cardinal bound,
uncountable-field transcendence degree, exact single/all-coordinate detection.
CS03: polynomial-evaluation continuity and closed zero relations.
CS05: degree of every nonempty subset of an independent family, empty degree,
cardinal subset selection and exact arbitrary spectrum.
CS06: CH cardinal equivalences, intermediate-subset identity, continuum-value
specialization, analytic spectrum receiver.
CS07: exact conditional root including zero Hausdorff dimension.

## Remaining proof-provider inputs (not axioms)

1. CS03EmptyInterior K — multiblock polynomial empty interior.
2. CS04AnalyticCantor — uncountable analytic real set contains a compact Cantor copy.
3. CS04PerfectFusion K — countable-relation fusion inside the given Cantor carrier.

CS03: use MvPolynomial.sumRingEquiv to rewrite a polynomial in a disjoint
sum of variables as an iterated polynomial. Nonzero implies a nonzero
coefficient polynomial. Induct on the earlier blocks and choose the last
block outside a countable KX04 fiber. Transfer coefficients via the
injective algebraMap K C. Every nonempty open subset of a perfect real set
is uncountable. This works relative to arbitrary perfect compact carriers.

CS04 analytic extraction: the foundation contains MeasureTheory.AnalyticSet
(MeasureTheory/Constructions/Polish/Basic.lean), whose nonempty case is
continuous image of Baire space, and the CantorScheme construction.
For any uncountable image, the points with a countable local intersection
are countable by a countable basis. Thus uncountably many condensation
points remain. Given a Baire cylinder of uncountable image, choose two
disjoint small target neighborhoods with uncountable intersections.
Continuity and the countably many longer cylinders give one extending
cylinder of uncountable image in each neighborhood. Recursively split,
increase prefix lengths and decrease target diameters. Every binary branch
determines a Baire point. Composition gives a continuous injection into the
original analytic set, not just its closure. The compact Cantor image is
perfect and homeomorphic to Cantor space. Perfect.exists_nat_bool_injection
already exists for nonempty perfect sets, not for arbitrary analytic sets;
no full analytic perfect-set provider has been identified.

CS04 fusion: enumerate all nonzero finite-block polynomials over K.
At each level split the finitely many nonempty clopen cylinders into two
disjoint smaller cylinders. For every ordered tuple of distinct current
nodes and each of the first n relations of matching arity, refine the
coordinate neighborhoods to a clopen product avoiding the relation.
Closedness and empty interior permit each finite refinement, which
preserves prior avoidance. Every distinct tuple of limiting branches
eventually has distinct prefixes and avoids each enumerated relation.
Group the finite support of a polynomial on P × DirichletLIndex into its
distinct parameter blocks. This gives joint, not merely pointwise,
algebraic independence. No positive-dimensional measure preservation is asserted.

## Native work-check targets (not submitted)

Package Irrationality-operator; opt-in library RoyalCourtIdentities.
1. +FRONTDOOR_SPECIALISATION_2.ROYAL_COURT_IDENTITIES.CS02_Native_Target:leanArts
2. +FRONTDOOR_SPECIALISATION_2.ROYAL_COURT_IDENTITIES.Cardinal_Native_Target:leanArts
3. +FRONTDOOR_SPECIALISATION_2.ROYAL_COURT_IDENTITIES.Conditional_Target_Theorem:leanArts

Existing KINGS source and receipts and the default Lake target are unchanged.
No worker assignment, local Lean/Lake/kernel run, CI polling or new axiom.
A native work pass is not final certification.


## CS03 source-provider reduction

The generic finite-rectangle theorem selects an entire independent block in
each uncountable rectangle coordinate. Recursively choose the tail tuple,
adjoin all its readouts to the countable coefficient field, and use the
existing KX05 uniform exclusion theorem over that countable intermediate
field to choose the first block. The Mathlib theorem
AlgebraicIndependent.sumElim_comp joins the blocks. An injective reindexing
identifies the sum indices with Fin (n+1) × DirichletLIndex. This proves
joint independence without polynomial coefficient-splitting calculations.

Every nonempty relatively open patch of a perfect real set contains the
perfect closure of a smaller ball intersection. FRONTDOOR's existing
cardinality_eq_continuum_of_perfect shows that patch is uncountable.
A nonempty open subset of the finite product contains a rectangle of such
patches, which therefore contains a jointly independent tuple. No nonzero
polynomial can vanish throughout that rectangle.

The endpoint cs03_emptyInterior_native K and the exact local native facade
are prepared source, NOT a native pass. It adds an implementation dependency
on the CS02 countable-adjoin bound, without changing the mathematical target.
The old three-input receiver remains historical. The new
KINGS_CARDINAL_SPECTRUM_THEOREM_of_perfect_providers has just two explicit
proof inputs: CS04AnalyticCantor and CS04PerfectFusion K.
No CH assumption, new axiom, sorry or admission is introduced.

New work-check candidates (not submitted):
- +FRONTDOOR_SPECIALISATION_2.ROYAL_COURT_IDENTITIES.CS03_Native_Target:leanArts
- +FRONTDOOR_SPECIALISATION_2.ROYAL_COURT_IDENTITIES.Reduced_Target_Theorem:leanArts

Existing CS02 request remains immutable and its native result is UNKNOWN.
