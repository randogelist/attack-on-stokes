# RE_ RESEARCH-INPUT REGISTER — ODD-ZETA IRRATIONALITY

Status: source prepared; Lean files remain _uncompiled.
Branch: main
Package: attack-on-zeta-odd
Classification: B-Tier conditional-on-research closure
Source benchmark: Fischler–Lai–Sprang–Zudilin, arXiv:2611.16156, §§2–5.
No default target or provider pin is changed.

## 1. Accepted AX input (not an RE)

AX_SOLOBOLO_ODD_ZETA_EQUIVALENCE remains the accepted, explicit SOLOBOLO
input. It supplies the canonical positive Gram representation of
  zeta(2k+3) - H_n^(2k+3).
It does NOT identify the signed weighted Pearson Hankel determinant with
that canonical positive Gram matrix.

The AX gives a parallel geometric conclusion. It is not the source of the
Pearson arithmetic contradiction and is not required for the count theorem.

## 2. Core research inputs

These RE names are proposition-valued interfaces, passed as data/arguments.
They are not installed with Lean's global axiom command.

### RE_PEARSON_PARAMETER_FAMILY
Choose the source parameters (s,n,B,Psi_B,Z_B,A_0,A_1,A_2) for every
sufficiently large odd s, with all source admissibility/reflection conditions.
The family also exposes a certified lowerCount(s) <= |Psi_B|.

### RE_PEARSON_SERIES_ABSOLUTE_CONVERGENCE
For every selected elimination-weight vector W and every admissible polynomial
P, the weighted progression summands are absolutely summable on each
(b,j)-progression. This validates the series interpretation of L_n(P).

### RE_PEARSON_NONVANISHING
For each selected elimination-weight vector W, there exists at least one
admissible Hankel size m with Delta_(n,m)(W) != 0.

### RE_PEARSON_ARITHMETIC_INTEGRALITY
For every admissible m, the SAME rational normalization applied to
Delta_(n,m)(W) is an integer, under the elimination-weight cancellation
hypotheses and the finite clearing of the complementary rational zeta values.

### RE_PEARSON_ANALYTIC_SMALLNESS
For every admissible m in the same range, the absolute value of that SAME
normalized determinant is < 1.

The quantifiers deliberately match: nonvanishing is existential; integer
normalization and analytic smallness cover every admissible m. Therefore the
nonzero determinant selected by RE_PEARSON_NONVANISHING is also an integer
of absolute value < 1, contradiction.

### RE_PEARSON_CARDINALITY_ASYMPTOTIC
The selected dilation/prime set Psi_B has the required quantitative size.
The formal interface is parameterized by a profile function through
RE_PEARSON_CARDINALITY_ASYMPTOTIC. The specialized input
RE_PEARSON_2_78_ASYMPTOTIC_CARDINALITY fixes c=2.78, while leaving the exact
profile normalization source-aligned. The target benchmark is, for every
epsilon>0 and sufficiently large odd s,

  (2.78 - epsilon) * sqrt(s*log(log(s))/log(s)) <= |Psi_B|.

The exact normalization of the asymptotic variable/profile must be aligned
with the cited paper when instantiating the profile. The Lean theorem
conditional_2_78_profile_bound transfers this size estimate to the count
of irrational odd zeta values.

## 3. Technical bridges, not research axioms

### PEARSON_FINITE_KERNEL_RANK_NULLITY — PROVED IN THE SKELETON

The module `exists_nonzero_rational_power_kernel` constructs a nonzero
rational vector in the kernel of the finite power matrix
  A(k,b) = b^(2*k+3),
using `LinearMap.ker_ne_bot_of_finrank_lt` and
`Module.finrank_pi`. The finite kernel is therefore no longer an RE input.

The implementation stores the kernel vector on the finite subtype `Psi_B`.
It defines `kernelWeightDenominator` as the product of the finitely many
positive rational denominators and `integerizedKernelWeight` as the resulting
integer coordinate. The lemmas `integerizedKernelWeight_cast`,
`exists_nonzero_integerized_kernel_coordinate`, and
`integerizedKernelWeight_annihilates_int` specify the common-scalar
identity, nonzero property, and integer annihilation. The Pearson functional
and determinant now consume this integerized vector. The remaining source
instantiation must align the published determinant normalization with this
common scalar.

### PEARSON_COMMON_DENOMINATOR_BRIDGE
The finite set of rational kernel coordinates and complementary rational
odd-zeta values admits a common positive integer denominator. This is finite
rational arithmetic, not an analytic research assumption.

### PEARSON_SERIES_CONVERGENCE_BRIDGE
The summand has the source-prescribed decay after symmetrization. Its absolute
convergence should be derived from the rational function's degree and pole
structure where possible; it is exposed as an RE interface only until the
Lean proof is supplied.

## 4. Optional research adapter to UIG

### RE_UIG_HURWITZ_PEARSON_EXACT_ADAPTER
An exact finite identity expressing the source Pearson functional L_n(P) as
a rational linear combination of the actual UIG Hurwitz jets and rational
correction terms. This is NOT required for the published Pearson irrationality
count. It is required only to claim that the published signed Pearson
functional is natively contained in the common UIG generator.

### RE_SOLOBOLO_PEARSON_GRAM_IDENTIFICATION
A still stronger optional identity would identify the signed Pearson Hankel
matrix with a SOLOBOLO positive Gram matrix. This is not currently established
and must not be inferred from equality of canonical Hurwitz moments alone.
It is not needed for the conditional irrationality count.

## 5. Conditional closure theorem

The source-shaped module already proves the formal implication:

  PEARSON_FINITE_KERNEL_RANK_NULLITY (internal theorem)
  + RE_PEARSON_SERIES_ABSOLUTE_CONVERGENCE
  + RE_PEARSON_NONVANISHING
  + RE_PEARSON_ARITHMETIC_INTEGRALITY
  + RE_PEARSON_ANALYTIC_SMALLNESS
  => |Psi_B| <= number of irrational odd-zeta values up to s.

Adding RE_PEARSON_PARAMETER_FAMILY and
RE_PEARSON_CARDINALITY_ASYMPTOTIC transfers the quantitative size lower bound
to the irrationality count. Adding AX_SOLOBOLO_ODD_ZETA_EQUIVALENCE yields
the parallel canonical Gram-positivity package.

The Lean closure exports are:
  ODD_ZETA_PEARSON_RE_IRRATIONALITY_CLOSURE
    (Pearson RE inputs only: cofinal irrationality count),
  ODD_ZETA_RE_RESEARCH_CONDITIONAL_CLOSURE
    (the same count plus the accepted SOLOBOLO Gram-positivity output),
  conditional_2_78_profile_bound
    (quantitative transfer under RE_PEARSON_2_78_ASYMPTOTIC_CARDINALITY).

The result remains conditional until the RE inputs are instantiated from the
source proof or proved in Lean. No conclusion that every individual odd
zeta value is irrational follows.

## 6. Source modules

- OddZetaSOLOBOLOAX_uncompiled.lean
- PearsonPublishedFunctional_uncompiled.lean
- OddZetaResearchInputs_uncompiled.lean

The general PearsonWindowArithmetic and OddZetaIrrationalitySpine modules
remain as a source-agnostic determinant interface.


## Rank-nullity update (main)

The Pearson module now defines `pearsonPowerMatrix` with row type
`D.irrationalIndices` and column type `D.PsiB`. Its map on finite rational
function spaces has source dimension |Psi_B| and target dimension
|irrationalIndices|. Under the strict cardinality inequality, the kernel is
nontrivial by rank-nullity, producing a nonzero rational annihilator.

The elimination interface now stores rational weights on the finite subtype
`D.PsiB`. They are equivalent to the paper's integer weights after
multiplication by one common positive denominator. The determinant arithmetic
normalization must absorb this finite scalar; this is included in the
remaining normalization-instantiation work, not elevated to an analytic RE.


## Integer-weight normalization update (main)

The rational kernel vector is no longer passed directly into the Pearson
functional. It is converted coordinatewise to the integer-valued map
`integerizedKernelWeight W.weight`, using the product of all coordinate
denominators. The Pearson functional, Hankel matrix, and determinant now
take integer-weight maps. The research convergence/integrality/nonvanishing/
analytic interfaces are likewise indexed by the same integerized vector.

The exact finite identities are exposed by:
- `kernelWeightDenominator_pos`;
- `integerizedKernelWeight_cast`;
- `exists_nonzero_integerized_kernel_coordinate`;
- `integerizedKernelWeight_annihilates_rat`;
- `integerizedKernelWeight_annihilates_int`.

All five are source-prepared and remain uncompiled.


## Rational-to-integer determinant normalization (internal identity)

The source Pearson functional is now defined on both rational weights
(`pearsonFunctionalRat`) and integer weights (`pearsonFunctional`).
For a rational elimination vector (v:Psi_B\to\mathbb Q), define

  D(v) = product_{b in Psi_B} denominator(v_b),
  w_b = integerizedKernelWeight(v,b) in Z.

The coordinate identity proved in Lean is

  w_b = D(v) * v_b.

By linearity of the progression functional, every entry of the integer-weight
Pearson Hankel matrix is D(v) times the corresponding rational-weight entry.
The determinant is homogeneous of degree m, hence

  Delta_integer(v,m) = D(v)^m * Delta_rational(v,m).

The published rational normalization therefore transports as

  N_integer(v,m) = N_rational(m) / D(v)^m,

and the normalized determinant is exactly invariant:

  N_integer(v,m) * Delta_integer(v,m)
    = N_rational(m) * Delta_rational(v,m).

Lean declarations:
- `pearsonFunctionalRat`
- `pearsonFunctional_integerized_eq_commonDenominator`
- `pearsonHankelRat`, `pearsonDeterminantRat`
- `pearsonHankel_integerized_eq_commonDenominator`
- `pearsonDeterminant_integerized_eq_commonDenominator_pow`
- `integerizedPearsonNormalization_pos`
- `pearson_normalizedDeterminant_integerization_invariant`
- `integerizedPearson_integrality_of_rat`

The RE-01/02/03 interfaces now refer to the rational-weight Pearson
determinant and the source rational normalization. The construction
`determinantGatesOfRE` derives the integer-weight gates used by the
counting contradiction. Thus the rational-to-integer normalization
transport is no longer an RE hypothesis; the determinant estimates themselves
remain research inputs.

All affected Lean sources remain `_uncompiled`. This is source-level
formalization only, not a native work pass or mathematical certification.


## TRANS_62 — source Pochhammer arithmetic and partial-fraction receiver

New module: `PearsonPochhammerArithmetic_uncompiled.lean`.
Source: Fischler–Lai–Sprang–Zudilin, arXiv:2611.16156v1, Lemma 3.1,
Proposition 3.2 and equations (3.2)--(3.9).

Define d_n=lcm(1,...,n), f_(n,i)=n!^(i/n)*(i mod n)!,
U_i(t)=(t)_i/f_(n,i). The integer-weight source normalizer is exactly

  N_int(n,m)=d_n^(s*m)/(product_(i<m) f_(n,i))^2.

The polynomial coefficient matrix C is lower triangular with diagonal
1/f_(n,i). The finite matrix theorem gives

  det(d_n^s * C H_int C^T)=N_int(n,m)*det(H_int).

The integer-entry to integer-determinant step is internal. The source
readout C H_int C^T = [L_n(U_i U_j)] is explicitly a separate technical
hypothesis (PearsonPochhammerBasisReadout); it is not silently assumed to
follow from the definition of the infinite sum.

For the rational comparison determinant, the correct source-aligned scale
is N_rat(v,m)=D(v)^m*N_int(n,m), where D(v) is the common weight denominator.
This direction of transport reflects the paper's INTEGER weight convention.

The new local research input RE_PEARSON_PARTIAL_FRACTION_ARITHMETIC asks
for the actual scaled odd-zeta/finite-tail readout of each U_i U_j and
integrality of its scaled rational coefficients and finite-tail corrections.
The internal theorem partial_fraction_moment_integral cancels all irrational
coordinates using the constructed integer power-kernel and clears the
remaining rational zeta values with A0. The entrywise moment integrality
input then follows, and the previous determinant-integrality input is
received through RE_PEARSON_ARITHMETIC_INTEGRALITY_of_partial_fraction.

Still required: source-specific coefficient and fractional-tail denominator
estimates, exact partial-fraction/Hurwitz progression readout, finite-basis
readout (using convergence), and alignment of the source normalizer with
the nonvanishing/analytic estimates. The actual definitions of Psi_B, Z_B,
A1, A2 and sufficiently-large-n quantifiers must also be instantiated from
the paper. This module does not claim that Lemma 3.1 or Proposition 3.2
has been reconstructed without these remaining inputs.

Status: source prepared; uncompiled. No new global Lean axiom declaration.


## TRANS_63 — finite-basis linearity and fixed normalization

In PearsonPochhammerArithmetic_uncompiled.lean, the finite linearity theorem
pearsonFunctional_finset_combination derives the exact sum identity for the
actual progression functional from PearsonSeriesConvergence. The proof
moves finite combinations through the absolutely convergent inner series
and then through both outer finite sums.

For all admissible m, every monomial X^(a+b), a,b in Fin m, is admissible
because a+b+2 <= 2m. Expanding each sourceBasis polynomial and multiplying
the coefficient rows gives

  C_m H_m C_m^T = [L_n(U_i U_j)]_(i,j<m).

The declaration pearsonPochhammerBasisReadout_of_convergence derives the
previously separate basis-readout proposition from the existing convergence
RE. source_normalized_moment_det_identity supplies the corresponding actual
moment determinant equality.

The new PearsonSourceSizeSelection retains only admissible sizes and their
range proofs. sourceAlignedDeterminantScale fixes the rational normalizer
definitionally to D(v)^m times the integer-weight source normalizer.
source_aligned_arithmetic_integrality derives the determinant-integrality
gate from the localized partial-fraction arithmetic RE and existing
convergence. No separate readout or normalization-equality input is needed.

PearsonPochhammerResearchInstance.toResearchInstance constructs the older
research receiver. ODD_ZETA_POCHHAMMER_RE_CONDITIONAL_CLOSURE is the cofinal
count receiver using the localized RE.

This supersedes the earlier open basis-readout obligation at the source
level. All new/modified Lean sources remain _uncompiled. Actual coefficient
and tail bounds, exact partial-fraction/progression identification, analytic
nonvanishing and decay, and the sufficiently-large-n parameter selection
remain uninstantiated. No formal native pass or mathematical promotion is
claimed.


## TRANS_64 — partial-fraction reflection and finite cutoff

The new PoleArithmetic namespace in PearsonPochhammerArithmetic_uncompiled.lean
formalizes the following source-level steps, using the existing parameter
record rather than a new abstract moment function.

* rising_reflection, Rn_reflection, sourceQ_reflection:
  even n, odd s and the shift-set involution theta -> 1-theta give
  Q(-t-n)=-Q(t) for the concrete symmetrized summand.
* poleExpansion_reflection, antisymmetrizedCoefficients_reflection:
  a reflection-compatible array is obtained by replacing a_(r,h) with
  (a_(r,h)-(-1)^r*a_(r,n-h))/2. On the nonpole domain where the
  original expansion is exact, it still represents Q. This avoids
  assuming a separate partial-fraction uniqueness theorem.
* antisymmetrized_even_poleTotal_zero: all even-order totals cancel.
* finite_shift_sum, complete_pole_cutoff, odd_pole_cutoff:
  before taking any limit, the shifted progression cutoff is the
  sum of the unshifted order totals, a negative finite head, and a
  moving finite endpoint. No infinite harmonic series is split.
* scaled_poleExpansion_tendsto, simple_poleTotal_zero_of_decay:
  the limit of t times a finite pole expansion at t=N+1 is the
  total simple-pole coefficient. The source degree-to-decay estimate
  t*Q(t)->0 therefore implies that coefficient is zero.
* endCorrection_tendsto_zero, shifted_power_summable, odd_pole_tsum:
  after cancellation, the exact convergent readout is the sum of
  odd-order Hurwitz power series (r>=3) and the finite head correction.

The coefficient-array existence/readout and the concrete degree-to-decay
estimate remain to be instantiated for the actual Pochhammer function.
The coefficient rationality and denominator estimates have not been proved
by the real-valued pole-array algebra. In particular, proving the individual
finite corrections integral requires the source-specific arithmetic bounds;
it is not a consequence of reflection. The final finite dilation
multiplication formula relating the Hurwitz power series to ordinary zeta
also remains to be connected to the previous RE receiver.

All new declarations are source-prepared and uncompiled. No new RE is
declared for the cancellation identities themselves; no evidence promotion.


## TRANS_65 — Hurwitz dilation and rational pole-data receiver

The DilationArithmetic namespace in PearsonPochhammerArithmetic_uncompiled.lean
adds the following exact source-level identities.

- sum_range_blocks and hurwitz_dilation_cutoff partition the first b*N
  positive integers into N consecutive blocks, with residues 1,...,b.
- hurwitz_dilation passes the finite cutoff identity to the limit for r>1.
- positiveZetaSeries_eq_riemannZeta identifies the positive-integer series
  with the real part of the actual Mathlib riemannZeta value.
- dilated_odd_pole_readout and source_progression_dilation_readout retain
  every finite head correction and produce the ordinary odd-zeta readout.
- rationalPoleTotal_cast and rationalBlockCorrection_cast identify the
  explicitly defined rational residues and finite corrections with their
  real evaluations.
- source_functional_dilation_readout and source_scaled_dilation_readout
  derive the weighted readout using the existing integer elimination
  power sums. No independent dilation or weighted-readout premise remains.

The new RE_PEARSON_RATIONAL_POLE_DATA input supplies an exact rational
partial-fraction array for each admissible Pochhammer basis product,
a nonpole expansion, first-order source decay, and the scaled coefficient
and finite-correction integer bounds. The arithmetic bounds are on the
antisymmetrized array; division by two is not silently assumed harmless.
rationalAntisymmetrized_eq_of_reflection proves that an already
reflection-compatible source array is unchanged.

partial_fraction_arithmetic_of_rational_poles builds the previous
RE_PEARSON_PARTIAL_FRACTION_ARITHMETIC from this input and convergence.
ODD_ZETA_DILATION_RE_CONDITIONAL_CLOSURE is the new cofinal count receiver.

Remaining obligations: construct the exact rational partial fractions of
the source, prove the concrete degree-to-decay estimate and the source
coefficient/tail denominator bounds, derive the necessary convergence
and instantiate the source parameters and analytic determinant gates.
The fixed-n receiver does not establish a sufficiently-large-n choice
after selecting the elimination weights and their denominator.
The count concerns the number of irrational odd-zeta values, not the
irrationality of zeta(7) individually.

Status: source prepared; uncompiled. No new global Lean axiom declaration,
no native work pass or evidence promotion.
