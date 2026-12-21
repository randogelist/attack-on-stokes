# New.Rows

[All topics](README.md) · [RH entry](../../qqrh-part-a/QQRH_PartA/Combined.lean)

## New.Rows.SemiInvariantNorm

[Source](../../GRH/src/New/Rows/SemiInvariantNorm.lean) · 18 lines in the indexed edition

```text
Part of: Twisted theta forms lie on one line (see New.Rows.LineArithmetic).

This file: for products of polynomials, weights add and norm bounds multiply.
```

**Imports**  [`Lib.Adelic.CuspForms.DeltaForms`](Lib.Adelic.md#libadeliccuspformsdeltaforms)

**Used by**  [`New.Rows.StackedDeterminants`](New.Rows.md#newrowsstackeddeterminants)

## New.Rows.PartnerCut

[Source](../../GRH/src/New/Rows/PartnerCut.lean) · 38 lines in the indexed edition

```text
Part of: Twisted theta forms lie on one line (see New.Rows.LineArithmetic).

Part of: Integral comparison forms seeing the twist through one number (see
New.Rows.ComparisonForms).

This file: Stabiliser subgroup, data on columns; on that subgroup the datum is a product.
```

**Imports**  [`Lib.General.LinearAlgebra.BlockMatrices`](Lib.General.md#libgenerallinearalgebrablockmatrices)

**Used by**  [`New.Rows.StackedDeterminants`](New.Rows.md#newrowsstackeddeterminants)

## New.Rows.StackedDeterminants

[Source](../../GRH/src/New/Rows/StackedDeterminants.lean) · 336 lines in the indexed edition

```text
Records of the data and parameters used below, and names for their objects.

Dictionaries between two encodings of the same objects.

Set-up for this proof: Exchange of theta kernels with explicit determinant polynomials. A fixed
multiple of a theta kernel summed over a definite unitary group equals a kernel integrated over a
unitary group of no larger rank, with explicit determinant polynomials on both sides, times a
non-zero factor sized by Hecke L-values and the conductor. A block form moves the twist onto a
square block. Known: the first term identity between theta integrals of complementary
spaces, and determinant harmonics. See Gan–Qiu–Takeda, The regularized Siegel–Weil
formula, 2014 (after Kudla–Rallis, 1994; Ichino, 2004); Kashiwara–Vergne, On the Segal–Shale–Weil
representations and harmonic polynomials, 1978; Böcherer–Schulze-Pillot, Siegel modular forms and
theta series attached to quaternion algebras, 1991.

This file: Record of auxiliary dual pair: levels, characters, data, theta descent, Hecke test
polynomial. Record of the splitting of V, residue rings modulo squared level, generator idele.
Bordered determinant, trivial modulus, the carrier lift and the summing form. Products of bordered
determinants, their substitution law, and coordinates in a Schur basis.
```

**Imports**  [`New.Rows.SemiInvariantNorm`](New.Rows.md#newrowssemiinvariantnorm), [`New.Rows.PartnerCut`](New.Rows.md#newrowspartnercut), [`Lib.ClassField.HeckeCharacter.LevelModulus`](Lib.ClassField.md#libclassfieldheckecharacterlevelmodulus)

**Used by**  [`New.Curve.IntegralVacuum`](New.Curve.md#newcurveintegralvacuum), [`New.Forms.AuxiliaryPair`](New.Forms.md#newformsauxiliarypair), [`New.Rows.RealMatching`](New.Rows.md#newrowsrealmatching)

## New.Rows.MemberKernels

[Source](../../GRH/src/New/Rows/MemberKernels.lean) · 205 lines in the indexed edition

```text
Crude denominators and conjugate bounds for theta jets. For theta kernels between definite
unitary groups given by jets of finite sums of translates of the standard theta function, one
non-zero constant makes the values integral away from the denominators of the data and all
conjugates obey a Cauchy-type bound, and this bounds lifts, crude rows and test forms. Algebraicity
and integrality of jets of CM theta functions are known, and the crude clearing of denominators with
a Cauchy bound on conjugates is a standard computation, up to the explicit constants. Related work:
Bannai–Kobayashi, Algebraic theta functions and Eisenstein–Kronecker numbers, 2010; Kings–Sprang,
Eisenstein–Kronecker classes and integrality of critical values, 2019; Katz, p-adic L-functions for
CM fields, 1978.

Part of: Integral comparison forms seeing the twist through one number (see
New.Rows.ComparisonForms).

This file: Cauchy-type bounds for all conjugates of theta jets and Schur jets. Regular parameters
come from weights; bounds for rows and boxes. Integrality and conjugate bounds for theta kernels of
definite pairs; rational automorphy law. Point forms with prescribed residue datum: pairing, and
theta descent as a kernel. Kernel as a vector, the free level, and one class sum at that level.
```

**Imports**  [`New.Seesaw.MovedVacuumComb`](New.Seesaw.md#newseesawmovedvacuumcomb), [`New.Forms.AuxiliaryPair`](New.Forms.md#newformsauxiliarypair), [`New.Exchange.CrudeModularData`](New.Exchange.md#newexchangecrudemodulardata)

**Used by**  [`New.Rows.LineCoordinates`](New.Rows.md#newrowslinecoordinates), [`New.Columns.ChainValuation`](New.Columns.md#newcolumnschainvaluation), [`New.Rows.GluedFormTheta`](New.Rows.md#newrowsgluedformtheta)

## New.Rows.LineCoordinates

[Source](../../GRH/src/New/Rows/LineCoordinates.lean) · 265 lines in the indexed edition

```text
Set-up for this proof: records of the data and parameters of this proof, names for its objects.

Part of: Twisted theta forms lie on one line (see New.Rows.LineArithmetic).

This file: Names for index sets, characters, moduli and polynomials of the comparison construction.
Column counts of the weight add up to w_j − j − ⌊(t+k−1)/2⌋. Index sets, determinant data and
coefficient vectors for the one-line identity. Degree, denominator and size of coordinates of the
determinant product in Weyl's lattice.
```

**Imports**  [`Lib.LocalGL.TraceFormula.TraceComparison`](Lib.LocalGL.md#liblocalgltraceformulatracecomparison), [`Lib.Adelic.Hecke.ClassSumBounds`](Lib.Adelic.md#libadelicheckeclasssumbounds), [`New.Trace.GoodIdempotent`](New.Trace.md#newtracegoodidempotent), [`New.Rows.MemberKernels`](New.Rows.md#newrowsmemberkernels)

**Used by**  [`New.Rows.LineArithmetic`](New.Rows.md#newrowslinearithmetic), [`New.Exchange.GridModuli`](New.Exchange.md#newexchangegridmoduli), [`New.Filling.FillingData`](New.Filling.md#newfillingfillingdata)

## New.Rows.LineArithmetic

[Source](../../GRH/src/New/Rows/LineArithmetic.lean) · 96 lines in the indexed edition

```text
Twisted theta forms lie on one line. Explicit theta forms on U(W_j), whose coefficient vectors
are integral off the conductor and small when untwisted, are for every twist multiples of one
twist-free form, with squared ratio a product of Hecke L-value ratios and a power of the conductor's
norm, and this gives the number carrying the twist. The rank one case (the lift is a scalar of
square modulus an L-value), twisting on a square block and integral theta data are known. Related
work: T. Yang, Theta liftings and Hecke L-functions, 1997; Böcherer–Schmidt, p-adic measures
attached to Siegel modular forms, 2000; Harris–Li–Skinner, The Rallis inner product formula and
p-adic L-functions, 2005.

This file: Coefficient vectors are integral off the conductor and small when untwisted.
```

**Imports**  [`New.Columns.SizeEstimates`](New.Columns.md#newcolumnssizeestimates), [`New.Selmer.FitTwists`](New.Selmer.md#newselmerfittwists), [`New.Rows.LineCoordinates`](New.Rows.md#newrowslinecoordinates)

**Used by**  [`New.Exchange.TriangleLevelExponent`](New.Exchange.md#newexchangetrianglelevelexponent)

## New.Rows.RowVolume

[Source](../../GRH/src/New/Rows/RowVolume.lean) · 80 lines in the indexed edition

```text
Part of: The rows repay the cost of the idle directions (see New.Rows.LiftVolumeHeight).

This file: Volume of the chain on rows factors into volumes of single lifts.
```

**Imports**  [`New.Trace.GoodFormTransfer`](New.Trace.md#newtracegoodformtransfer)

**Used by**  [`New.Endgame.ShortAndEnough`](New.Endgame.md#newendgameshortandenough), [`New.Selmer.FitTwistsExist`](New.Selmer.md#newselmerfittwistsexist), [`New.Rows.ComparisonForms`](New.Rows.md#newrowscomparisonforms)

## New.Rows.RealMatching

[Source](../../GRH/src/New/Rows/RealMatching.lean) · 110 lines in the indexed edition

```text
Part of: Exchange of theta kernels with explicit determinant polynomials (see New.Rows.Carrier).

This file: Real-place matching of determinant polynomials via invariant functionals on Fock
space.
```

**Imports**  [`New.Rows.StackedDeterminants`](New.Rows.md#newrowsstackeddeterminants)

**Used by**  [`New.Rows.Carrier`](New.Rows.md#newrowscarrier)

## New.Rows.Carrier

[Source](../../GRH/src/New/Rows/Carrier.lean) · 168 lines in the indexed edition

```text
Exchange of theta kernels with explicit determinant polynomials. A fixed multiple of a theta
kernel summed over a definite unitary group equals a kernel integrated over a unitary group of no
larger rank, with explicit determinant polynomials on both sides, times a non-zero factor sized by
Hecke L-values and the conductor, and a block form moves the twist onto a square block. The first
term identity between theta integrals of complementary spaces and determinant harmonics are known.
Related work: Gan–Qiu–Takeda, The regularized Siegel–Weil formula, 2014 (after Kudla–Rallis, 1994;
Ichino, 2004); Kashiwara–Vergne, On the Segal–Shale–Weil representations and harmonic polynomials,
1978; Böcherer–Schulze-Pillot, Siegel modular forms and theta series attached to quaternion
algebras, 1991.

The carrier, one fixed form under all twists. The twisted theta kernel of an indefinite and a
definite unitary group of equal rank, summed against an explicit form, is a non-zero multiple of one
fixed non-zero holomorphic, rapidly decreasing form of level one, and the factor has modulus given
by Hecke L-values, so the twist survives only as a number. It is known that the theta lift of a
character in the stable range is non-zero and holomorphic. Related work: J.-S. Li, Non-vanishing
theorems for the cohomology of certain arithmetic quotients, 1992; Gan–Qiu–Takeda, The regularized
Siegel–Weil formula, 2014; T. Yang, Theta liftings and Hecke L-functions, 1997.

A class sum of a theta kernel as Hecke values. As the first step in turning the twist into a number,
the theta kernel of two definite unitary groups of the same even rank 2e with determinant data,
summed over the classes of one group, is a non-zero constant whose modulus is, up to a fixed factor
and conductor norms, a product of Hecke L-values at 1,…,e. In Rallis's formula at equal rank 2e for
a character, the central value folds by the functional equation into Hecke L-values at 1,…,e and a
conductor power, but the ramified local data need a computation. Related work: Yamana, L-functions
and theta correspondence for classical groups, 2014; C. Li, Geometric and arithmetic theta
correspondences (§2.4–2.5), 2024; Yang, Theta liftings and Hecke L-functions, 1997.

Part of: Twisted theta forms lie on one line (see New.Rows.LineArithmetic).

This file: Matched identity summed on a square block; datum reduces to one coset's class sum.
Exchange of theta kernels with explicit determinant polynomials and Hecke L-value constant. Twisted
theta class sums equal Hecke-value multiples of a constant and of the carrier.
```

**Imports**  [`New.Rows.RealMatching`](New.Rows.md#newrowsrealmatching), [`New.Exchange.ExchangeTheorem`](New.Exchange.md#newexchangeexchangetheorem)

**Used by**  [`New.Rows.NaturalFormNear`](New.Rows.md#newrowsnaturalformnear), [`New.Selmer.ValueFamilies`](New.Selmer.md#newselmervaluefamilies)

## New.Rows.SparseThetaSum

[Source](../../GRH/src/New/Rows/SparseThetaSum.lean) · 168 lines in the indexed edition

```text
Part of: Products of theta forms detect all good forms (see New.Rows.Separation).

This file: Crude formal degree bound; rotation argument isolating a value at a point where |F| is at
least half its supremum. Sparse
theta sums approximate a matrix coefficient; first minimum of Hom lattices.
```

**Imports**  [`New.Weil.FockCoeffDecay`](New.Weil.md#newweilfockcoeffdecay), [`Lib.DiscreteSeries.Holomorphic.NearMaximum`](Lib.DiscreteSeries.md#libdiscreteseriesholomorphicnearmaximum)

**Used by**  [`New.Rows.NaturalFormNear`](New.Rows.md#newrowsnaturalformnear)

## New.Rows.NaturalFormNear

[Source](../../GRH/src/New/Rows/NaturalFormNear.lean) · 140 lines in the indexed edition

```text
Part of: Products of theta forms detect all good forms (see New.Rows.Separation).

Part of: The carrier: one fixed form under all twists (see New.Rows.Carrier).

This file: The carrier is non-zero, of level one, rapidly decreasing and holomorphic. Combinations
of twist-free theta forms approximate a fixed test function at points away from the cusps (first
minimum bounded below).
```

**Imports**  [`New.Rows.Carrier`](New.Rows.md#newrowscarrier), [`New.Exchange.GridModuli`](New.Exchange.md#newexchangegridmoduli), [`Lib.Weil.Fock.ReproducingFormula`](Lib.Weil.md#libweilfockreproducingformula), [`New.Rows.SparseThetaSum`](New.Rows.md#newrowssparsethetasum)

**Used by**  [`New.Rows.Separation`](New.Rows.md#newrowsseparation)

## New.Rows.GluedFormTheta

[Source](../../GRH/src/New/Rows/GluedFormTheta.lean) · 363 lines in the indexed edition

```text
Some jet is no more divisible than predicted. For orders near the weights w, every prime p and
every p-adic embedding, some jet on a fixed number of copies, divided by one non-zero number with
small conjugates that serves all p, is no more divisible by p than the prime weight predicts, and
this upper bound on valuations is needed to divide out the Hecke values. Sharpness for one curve
(slope p/(p^2-1), attained in infinitely many degrees) is known. Related work: Bannai–Kobayashi,
Algebraic theta functions and Eisenstein–Kronecker numbers (arXiv v1, Thm 4.1), 2006;
Bannai–Kobayashi–Yasuda, Radius of convergence of the p-adic sigma function, 2017;
Schneider–Teitelbaum, p-adic Fourier theory, 2001; Bannai–Kobayashi, Integral structures on p-adic
Fourier theory, 2016.

Part of: Integral comparison forms seeing the twist through one number (see
New.Rows.ComparisonForms).

This file: Some jet with indicator datum is no more divisible than predicted, at every prime. Glued
lattices at the level primes and the product forms from which
the comparison forms are built. Theta descent of the
comparison forms is an average of products of two kernels.
```

**Imports**  [`New.Curve.KatzDivisibility`](New.Curve.md#newcurvekatzdivisibility), [`New.Columns.SizeEstimates`](New.Columns.md#newcolumnssizeestimates), [`New.Rows.MemberKernels`](New.Rows.md#newrowsmemberkernels)

**Used by**  [`New.Rows.MonomialCoefficientVector`](New.Rows.md#newrowsmonomialcoefficientvector)

## New.Rows.MonomialCoefficientVector

[Source](../../GRH/src/New/Rows/MonomialCoefficientVector.lean) · 86 lines in the indexed edition

```text
Set-up for this proof: general results applied to the objects of this proof.

Set-up for this proof: size bookkeeping for the data of this proof.

Part of: Each ratio of Hecke values repays one direction (see New.Rows.HeckeValueHeight).

This file: Crude exponential bounds for conjugates of cleared L-values. Integrality and size bounds
pass through translation and projection to good types. Integral invariant vector that reads the
coefficient of a monomial in given rows.
```

**Imports**  [`New.Rows.GluedFormTheta`](New.Rows.md#newrowsgluedformtheta), [`New.Seesaw.BesselGeneric`](New.Seesaw.md#newseesawbesselgeneric), [`New.Selmer.RankOneDenominator`](New.Selmer.md#newselmerrankonedenominator), [`New.Exchange.RowLadder`](New.Exchange.md#newexchangerowladder)

**Used by**  [`New.Rows.Separation`](New.Rows.md#newrowsseparation), [`New.Rows.MemberOrthogonality`](New.Rows.md#newrowsmemberorthogonality)

## New.Rows.Separation

[Source](../../GRH/src/New/Rows/Separation.lean) · 220 lines in the indexed edition

```text
Products of theta forms detect all good forms. For a finite family of choices with small
integral data, a good form on U(W_j) orthogonal to all products of the twist-free theta forms with
theta kernels of the complementary block is zero, and this non-degeneracy of the comparison forms is
needed to cancel the volumes of lifts. It is known that stable-range theta kernels reach all forms,
that maxima of forms avoid the cusps and that products span for GL(2). Related work: J.-S. Li,
Non-vanishing theorems for the cohomology of certain arithmetic quotients, 1992; Poor–Yuen, Linear
dependence among Siegel modular forms, 2000; Khuri-Makdisi, Moduli interpretation of Eisenstein
series, 2012.

Part of: Twisted theta forms lie on one line (see New.Rows.LineArithmetic).

This file: The main result `Data.eq_zero_of_integral_fNatural_tableTheta`. Hodge–Tate jumps of the
data lie in low or high windows. The three character
pairs and the product of Hecke value ratios. Untwisted Hecke value is large against parallel weight,
giving negative height. One twist-free form is a multiple, possibly zero here, of each twisted theta
form, with L-value
ratio. Level and holomorphic weight of the twist-free theta form.
```

**Imports**  [`New.Rows.NaturalFormNear`](New.Rows.md#newrowsnaturalformnear), [`New.Exchange.AlgebraicPartConjugates`](New.Exchange.md#newexchangealgebraicpartconjugates), [`New.Filling.DegreeBounds`](New.Filling.md#newfillingdegreebounds), [`New.Rows.MonomialCoefficientVector`](New.Rows.md#newrowsmonomialcoefficientvector), [`New.Selmer.HeckeStableSubspaces`](New.Selmer.md#newselmerheckestablesubspaces)

**Used by**  [`New.Filling.RowDimension`](New.Filling.md#newfillingrowdimension), [`New.Rows.HeckeValueHeight`](New.Rows.md#newrowsheckevalueheight)

## New.Rows.MemberOrthogonality

[Source](../../GRH/src/New/Rows/MemberOrthogonality.lean) · 128 lines in the indexed edition

```text
Non-lifts sharing one Hecke root have zero theta periods. A form on a definite U(V) killed by
theta descent, by reflection sums at the level (as good forms are), and by a Hecke polynomial at one
split place at the smallest root of lifts has zero theta periods over U(V₂), where V=V₁⊕V₂ and V₁
has small rank, so the test forms are orthogonal to it. It is known that vanishing of lifts in a
theta tower kills theta periods on a subgroup. Related work: C. Wu, Poles of Eisenstein series and
theta lifts for unitary groups, arXiv 2104.11954, 2021; Ginzburg–Jiang–Soudry, Poles of L-functions
and theta liftings for orthogonal groups, 2009; Jiang–Wu, On (χ,b)-factors of cuspidal automorphic
representations of unitary groups I, 2016; Rallis, On the Howe duality conjecture, 1984.

This file: Forms killed by θ, the reflection sums and one Hecke polynomial have zero
theta periods; comparison forms are orthogonal to them.
```

**Imports**  [`Lib.Shimura.ComplexTheta.PeriodVanishing`](Lib.Shimura.md#libshimuracomplexthetaperiodvanishing), [`New.Rows.MonomialCoefficientVector`](New.Rows.md#newrowsmonomialcoefficientvector)

**Used by**  [`New.Rows.HeckeValueHeight`](New.Rows.md#newrowsheckevalueheight), [`New.Rows.CartanIntegrality`](New.Rows.md#newrowscartanintegrality)

## New.Rows.HeckeValueHeight

[Source](../../GRH/src/New/Rows/HeckeValueHeight.lean) · 227 lines in the indexed edition

```text
Each ratio of Hecke values repays one direction. At the chosen twists, with valuations bounded
by test forms and class group characters, the inverse of a ratio of twisted to untwisted Hecke
L-values has height at most a small error minus the cost of one direction of a lift, so the product
of about k such ratios has height at most a small error minus k·`Data.dirCost`. Norms of lifts of
Hecke characters as
L-values, their divisibility via congruences and divisibility at inert primes are known. Related
work: Prasanna, Integrality of a ratio of Petersson norms, 2006; Coates–Liang–Sujatha,
Tate–Shafarevich group for elliptic curves with CM II, 2010 (after Katz, 1977); Y.-S. Lee, Hida
family of theta lift from U(1) to definite U(2), 2024.

This file: Inverse ratio of twisted Hecke values has height repaying one direction; product
version.
```

**Imports**  [`New.Rows.MemberOrthogonality`](New.Rows.md#newrowsmemberorthogonality), [`New.Rows.Separation`](New.Rows.md#newrowsseparation)

**Used by**  [`New.Rows.LiftVolumeHeight`](New.Rows.md#newrowsliftvolumeheight)

## New.Rows.CartanIntegrality

[Source](../../GRH/src/New/Rows/CartanIntegrality.lean) · 66 lines in the indexed edition

```text
Part of: Integral comparison forms seeing the twist through one number (see
New.Rows.ComparisonForms).

This file: Denominator lost by the Cartan product at the glued lattice.
```

**Imports**  [`New.Rows.MemberOrthogonality`](New.Rows.md#newrowsmemberorthogonality)

**Used by**  [`New.Rows.ComparisonForms`](New.Rows.md#newrowscomparisonforms)

## New.Rows.ComparisonForms

[Source](../../GRH/src/New/Rows/ComparisonForms.lean) · 227 lines in the indexed edition

```text
Integral comparison forms seeing the twist through one number. There are forms on a definite unitary group, integral off the twist's conductor, short when untwisted and orthogonal as the congruence bound requires, whose descents to U(W_j) detect all good forms and see the twist only through one number made of Hecke L-values, and they cancel a lift's unknown volume. Integral forms pairing with a lift to an explicit L-value (pullback, seesaw) are known in low rank. Related work: Böcherer–Dummigan–Schulze-Pillot, Yoshida lifts and Selmer groups, 2012; Y.-S. Lee, Hida family of theta lift from U(1) to definite U(2), 2024; Prasanna, Integrality of a ratio of Petersson norms, 2006.
```

**Imports**  [`New.Rows.RowVolume`](New.Rows.md#newrowsrowvolume), [`New.Filling.FillingTheorem`](New.Filling.md#newfillingfillingtheorem), [`New.Rows.CartanIntegrality`](New.Rows.md#newrowscartanintegrality)

**Used by**  [`New.Rows.LiftVolumeHeight`](New.Rows.md#newrowsliftvolumeheight)

## New.Rows.LiftVolumeHeight

[Source](../../GRH/src/New/Rows/LiftVolumeHeight.lean) · 118 lines in the indexed edition

```text
The rows repay the cost of the idle directions. The volume of the chain of lifts on the D rows
is a controlled factor times the volumes of m single lifts, and at the chosen twists each
untwisted-to-twisted ratio of these has height at most D times (a small error minus the cost of k
directions), which gives the lower bound that cancels this cost. Bounding the norm of a lift
by an integral form and a congruence denominator is known for one eigenform. Related work:
Böcherer–Dummigan–Schulze-Pillot, Yoshida lifts and Selmer groups, 2012; X. Zhang, Special L-values
and Selmer groups of Siegel modular forms of genus 2, 2018; Hida, Congruences of cusp forms and
special values of their zeta functions, 1981.

This file: Height bound for untwisted over twisted volume of one lift on good forms.
```

**Imports**  [`New.Rows.HeckeValueHeight`](New.Rows.md#newrowsheckevalueheight), [`New.Rows.ComparisonForms`](New.Rows.md#newrowscomparisonforms)

**Used by**  [`New.Endgame.LongForms`](New.Endgame.md#newendgamelongforms)
