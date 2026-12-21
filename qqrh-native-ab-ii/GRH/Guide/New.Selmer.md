# New.Selmer

[All topics](README.md) · [RH entry](../../qqrh-part-a/QQRH_PartA/Combined.lean)

## New.Selmer.FitTwists

[Source](../../GRH/src/New/Selmer/FitTwists.lean) · 255 lines in the indexed edition

```text
Set-up for this proof: records of the data and parameters of this proof, names for its objects.

Set-up for this proof: general results applied to the objects of this proof.

This file: Adjoint of the Hecke polynomial operator in each Galois-conjugate Petersson product.
Projecting tested forms to lifts does not increase any conjugate norm. Hecke algebra off the level,
eigenspaces and their projections on the proof's spaces. Auxiliary theta descent as a map of forms,
its equivariance and adjoint. Spaces of lifts, ramified and rank-one pairs, budget; what a good
twist family satisfies.
```

**Imports**  [`New.Heights.Heights`](New.Heights.md#newheightsheights), [`Lib.LocalGL.TraceFormula.ChangingSigns`](Lib.LocalGL.md#liblocalgltraceformulachangingsigns), [`New.Exchange.AlgebraicPartDefs`](New.Exchange.md#newexchangealgebraicpartdefs)

**Used by**  [`New.Exchange.CharacterLiftNorm`](New.Exchange.md#newexchangecharacterliftnorm), [`New.Rows.LineArithmetic`](New.Rows.md#newrowslinearithmetic), [`New.Exchange.GridModuli`](New.Exchange.md#newexchangegridmoduli)

## New.Selmer.LevelPlacesChosen

[Source](../../GRH/src/New/Selmer/LevelPlacesChosen.lean) · 82 lines in the indexed edition

```text
Set-up for this proof: records of the data and parameters of this proof, names for its objects.

Also holds known results stated on this proof's data: ℓ-adic avatar of an algebraic Hecke character
and its local behaviour (known result; see Lib.GaloisRep.Main.AvatarCompatibility).

This file: Avatars of algebraic characters: conjugate duality, inertia action; names for Galois
group and places. Apt tuples sit at chosen places; distinct N-th roots of
unity in ℚ̄_ℓ are at least ‖N‖ apart.
```

**Imports**  [`Lib.GaloisRep.Main.AvatarCompatibility`](Lib.GaloisRep.md#libgaloisrepmainavatarcompatibility), [`New.Exchange.TriangleLevelExponent`](New.Exchange.md#newexchangetrianglelevelexponent)

**Used by**  [`New.GaloisRep.LabelUniqueness`](New.GaloisRep.md#newgaloisreplabeluniqueness), [`New.Selmer.RankOneDenominator`](New.Selmer.md#newselmerrankonedenominator), [`New.Selmer.AptTupleDefs`](New.Selmer.md#newselmerapttupledefs)

## New.Selmer.RankOneDenominator

[Source](../../GRH/src/New/Selmer/RankOneDenominator.lean) · 62 lines in the indexed edition

```text
Set-up for this proof: general results applied to the objects of this proof.

Part of: A twist with few congruences for each prime (see New.Selmer.FitTwistsExist).

This file: Rank-one denominator bound for test forms by averaging over classes of U(1).
```

**Imports**  [`New.Selmer.LevelPlacesChosen`](New.Selmer.md#newselmerlevelplaceschosen)

**Used by**  [`New.Rows.MonomialCoefficientVector`](New.Rows.md#newrowsmonomialcoefficientvector)

## New.Selmer.BlocksAndCocycles

[Source](../../GRH/src/New/Selmer/BlocksAndCocycles.lean) · 49 lines in the indexed edition

```text
Part of: Crystalline losses above ℓ are affordable (see New.Selmer.RibetElement).

This file: Cocycles obeying relations among u(g)-1, extension by Artin-Rees; blocks of a lift.
```

**Imports**  [`Lib.ClassField.Places.SelmerDefs`](Lib.ClassField.md#libclassfieldplacesselmerdefs)

**Used by**  [`New.Selmer.DeterminantBound`](New.Selmer.md#newselmerdeterminantbound), [`New.Selmer.RibetFirstOrder`](New.Selmer.md#newselmerribetfirstorder)

## New.Selmer.DeterminantBound

[Source](../../GRH/src/New/Selmer/DeterminantBound.lean) · 116 lines in the indexed edition

```text
Part of: Denominator of projection to lifts, without the even part (see
New.Selmer.DenominatorBound).

Part of: Crystalline losses above ℓ are affordable (see New.Selmer.RibetElement).

Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes (known
result; see Lib.ClassField.Places.LocalFrobenius).

This file: Bloch–Kato finite condition at places above ℓ as relations on global cocycles. Conditions
on Hodge-Tate jumps of a row; explicit crystalline loss per prime. Dictionary between complex
embeddings, places above l and cosets of local Galois groups. Operators clearing denominators at
each eigenvector combine to bound the Gram determinant.
```

**Imports**  [`New.Selmer.BlocksAndCocycles`](New.Selmer.md#newselmerblocksandcocycles), [`Lib.PadicHodge.WachKisin.HodgeFrame`](Lib.PadicHodge.md#libpadichodgewachkisinhodgeframe), [`New.Data.Weights`](New.Data.md#newdataweights)

**Used by**  [`New.Selmer.AptTupleDefs`](New.Selmer.md#newselmerapttupledefs), [`New.Selmer.ThickSpacing`](New.Selmer.md#newselmerthickspacing)

## New.Selmer.AptTupleDefs

[Source](../../GRH/src/New/Selmer/AptTupleDefs.lean) · 108 lines in the indexed edition

```text
Set-up for this proof: records of the data and parameters of this proof, names for its objects.

Part of: Galois representations of theta lifts: irreducible block plus string (see
New.Selmer.RowsExist).

This file: here (unlike New.Rows, New.Columns, where they are forms) a column is a conjugate
self-dual ℓ-adic representation with prescribed jumps, unramified off S and ℓg, and a row is one
with S empty whose lattices span all matrices. Also the Selmer length bound and the unit cr_ℓ.
Apt labels, idempotents, normalising character, labelled columns, row-plus-string predicate.
```

**Imports**  [`New.Selmer.DeterminantBound`](New.Selmer.md#newselmerdeterminantbound), [`New.Selmer.LevelPlacesChosen`](New.Selmer.md#newselmerlevelplaceschosen)

**Used by**  [`New.Selmer.AptTuples`](New.Selmer.md#newselmerapttuples)

## New.Selmer.AptTuples

[Source](../../GRH/src/New/Selmer/AptTuples.lean) · 76 lines in the indexed edition

```text
Set-up for this proof: size bookkeeping for the data of this proof.

Set-up for this proof: records of the data and parameters of this proof, names for its objects.

This file: Divisibility and counting bookkeeping at the level; lattice versus representation
dictionary. Basic properties of apt label tuples and their idempotents; a place off the level.
```

**Imports**  [`New.Selmer.AptTupleDefs`](New.Selmer.md#newselmerapttupledefs)

**Used by**  [`New.Selmer.HeckeStableSubspaces`](New.Selmer.md#newselmerheckestablesubspaces), [`New.Selmer.ValueFamilies`](New.Selmer.md#newselmervaluefamilies)

## New.Selmer.HeckeStableSubspaces

[Source](../../GRH/src/New/Selmer/HeckeStableSubspaces.lean) · 118 lines in the indexed edition

```text
This file: the auxiliary pairs have apt labels; representations attached to eigenforms are
conjugate self-dual, and local conditions pass to the conjugate place; a Hecke-stable space of forms
has a Hecke-stable complement and is spanned by its isotypic vectors.

Also holds known results stated on this proof's data: Potentially crystalline representations,
Hodge–Tate weights, Weil–Deligne Frobenius (known result; see
Lib.PadicHodge.Crystalline.RegularityFrobenius).

Also holds known results stated on this proof's data: Galois representations attached to forms on
definite unitary groups (known result; see Lib.GaloisRep.Main.AvatarCompatibility).
```

**Imports**  [`Lib.Adelic.CuspForms.BaseLevel`](Lib.Adelic.md#libadeliccuspformsbaselevel), [`New.Selmer.AptTuples`](New.Selmer.md#newselmerapttuples)

**Used by**  [`New.Rows.Separation`](New.Rows.md#newrowsseparation), [`New.Selmer.LabelledColumns`](New.Selmer.md#newselmerlabelledcolumns), [`New.Selmer.HeckeString`](New.Selmer.md#newselmerheckestring)

## New.Selmer.Corepresentable

[Source](../../GRH/src/New/Selmer/Corepresentable.lean) · 262 lines in the indexed edition

```text
Set-up for this proof: Galois cohomology in degrees ≤ 2: Shapiro, Hilbert 90, Kummer, symbols,
Herbrand quotient. Source: J.-P. Serre, Galois Cohomology (1997); Neukirch–Schmidt–Wingberg,
Cohomology of Number Fields (2nd ed. 2008), Ch. I, VI; Atiyah–Wall, Cohomology of groups, in
Cassels–Fröhlich (1967), IV §8. Form here: Explicit continuous cocycles only; Shapiro's lemma only
as injectivity; corestriction is summation on functions on a coset space; Tate's lemma on the
Herbrand quotient is an index formula for a group of prime order.

Set-up for this proof: Ribet's method with congruent blocks and tied auxiliary primes. Ribet's
method in any rank, with congruent blocks and tied primes, gives a Hecke element, polynomial in the
tie parameters, that kills a determinant vanishing on lifts modulo the ties. On lifts it has no term
below the product of all parameters, whose coefficient has valuation bounded without the even
classes. Literature: Fitting-ideal forms of Ribet's method are known for distinct blocks in any rank
and congruent characters in rank 2. Related work: Dasgupta–Kakde–Silliman–Wang, The residually
indistinguishable case of Ribet's method for GL2, 2023; Bellaïche–Chenevier, Families of Galois
representations and Selmer groups, 2009; Urban, Selmer groups and the Eisenstein–Klingen ideal,
2001.

Part of: One anticyclotomic twist makes all Selmer groups short (see New.Selmer.TwistForRows).

Part of: Tied conditions at new primes shrink Selmer groups (see New.Selmer.TwistTheorem).

This file: New primes with anticyclotomic characters, auxiliary sets, families of interpolated
L-values. Anticyclotomic character of order ℓ^N ramified at one new prime with prescribed Frobenius.
Even classes, new places with tame generators, triangular system of primes. Balanced
representations, pencils of tied primes, ties, twists at a point. Selmer groups are finitely
presented: cocycles unramified off S read at finitely many points.
```

**Imports**  [`Lib.ClassField.GaloisCohomology.TameCocycles`](Lib.ClassField.md#libclassfieldgaloiscohomologytamecocycles)

**Used by**  [`New.Selmer.ValueFamilies`](New.Selmer.md#newselmervaluefamilies), [`New.Selmer.LinePointPowers`](New.Selmer.md#newselmerlinepointpowers)

## New.Selmer.ValueFamilies

[Source](../../GRH/src/New/Selmer/ValueFamilies.lean) · 141 lines in the indexed edition

```text
Set-up for this proof: general results applied to the objects of this proof.

Also holds known results stated on this proof's data: Integral group-ring elements interpolating
twisted Hecke L-values, with norm relations. Source: N. Katz, p-adic L-functions for CM fields,
Invent. Math. 49 (1978); construction as theta elements: Bertolini, Darmon, Invent. Math. 126
(1996), adelic form Chida, Hsieh, J. reine angew. Math. 741 (2018); Euler factor: Tamagawa, Ann. of
Math. 77 (1963). Form here: Tame anticyclotomic twists of a fixed modulus, integral at all primes
away from it at once. At integers from 2 on the element is the squared norm of a theta lift from
U(1); at 1 it is a theta period on U(2) times its conjugate and gives the squared value. Adding a
place multiplies by Euler factors.

This file: Group-ring interpolation of twisted Hecke values, carried to the Galois side as
families.
```

**Imports**  [`New.Selmer.Corepresentable`](New.Selmer.md#newselmercorepresentable), [`New.Rows.Carrier`](New.Rows.md#newrowscarrier), [`New.Selmer.AptTuples`](New.Selmer.md#newselmerapttuples)

**Used by**  [`New.Selmer.RowBalanced`](New.Selmer.md#newselmerrowbalanced), [`New.Selmer.LabelledColumns`](New.Selmer.md#newselmerlabelledcolumns)

## New.Selmer.ThickSpacing

[Source](../../GRH/src/New/Selmer/ThickSpacing.lean) · 72 lines in the indexed edition

```text
Part of: Crystalline losses above ℓ are affordable (see New.Selmer.RibetElement).

This file: Spacing lemma: no three thick places (`Data.thick`) in a short Frobenius arc;
thick embeddings have the same sign if ℓ divides `Data.cycloConductor`.
```

**Imports**  [`New.Selmer.DeterminantBound`](New.Selmer.md#newselmerdeterminantbound)

**Used by**  [`New.Selmer.CrystallineRank`](New.Selmer.md#newselmercrystallinerank)

## New.Selmer.CrystallineRank

[Source](../../GRH/src/New/Selmer/CrystallineRank.lean) · 49 lines in the indexed edition

```text
Part of: Crystalline losses above ℓ are affordable (see New.Selmer.RibetElement).

Part of: Bloch–Kato finite local condition: rank formula and size of its annihilator (known result;
see Lib.PadicHodge.BlochKato.BlochKato).

This file: the rank of the crystalline cocycles Z_f(L) is rk L plus the number of negative
Hodge–Tate weights; so a power of ℓ that maps Z_f(L) into a submodule bounds the quotient in
length.
```

**Imports**  [`New.Selmer.ThickSpacing`](New.Selmer.md#newselmerthickspacing), [`Lib.ClassField.LocalDuality.CrystallineDuality`](Lib.ClassField.md#libclassfieldlocaldualitycrystallineduality)

**Used by**  [`New.Selmer.RowBalanced`](New.Selmer.md#newselmerrowbalanced), [`New.Selmer.CrystallineBound`](New.Selmer.md#newselmercrystallinebound), [`New.Selmer.TateTwistSteps`](New.Selmer.md#newselmertatetwiststeps)

## New.Selmer.RootsOfUnityPoints

[Source](../../GRH/src/New/Selmer/RootsOfUnityPoints.lean) · 97 lines in the indexed edition

```text
Roots of unity keeping polynomial valuations low, in any degree. One polynomial in the values of
a twist on tame inertia bounds the twisted Selmer length at all points and is sharp at a chosen one,
and finitely many integral polynomials of any degree that are little divisible at points near 1 stay
so at powers of one tuple of ℓ-power roots of unity, which then defines the twist. A degree-free
bound at some ℓ-power root of unity for one element is known and the determinant step is base change
of Fitting ideals. Related work: Kriz–Nordentoft, Horizontal p-adic L-functions, 2023; Serban, An
infinitesimal p-adic multiplicative Manin–Mumford conjecture, 2018; Kurihara, The structure of
Selmer groups of elliptic curves and modular symbols, 2014.

This file: ℓ-power roots of unity keep valuations of polynomials of any degree low.
```

**Imports**  [`Lib.General.NumberTheory.Valuation`](Lib.General.md#libgeneralnumbertheoryvaluation)

**Used by**  [`New.Selmer.TwistTheorem`](New.Selmer.md#newselmertwisttheorem)

## New.Selmer.LinePointPowers

[Source](../../GRH/src/New/Selmer/LinePointPowers.lean) · 88 lines in the indexed edition

```text
Part of: Tied conditions at new primes shrink Selmer groups (see New.Selmer.TwistTheorem).

Part of: Roots of unity keeping polynomial valuations low, in any degree (see
New.Selmer.RootsOfUnityPoints).

This file: Mirror lemma: relations isotropic on a coset are few, killed by a scalar difference. One
polynomial bounds twisted Selmer lengths everywhere, sharply at a chosen point. Points on the line
through a root of unity are almost roots of unity.
```

**Imports**  [`New.Selmer.Corepresentable`](New.Selmer.md#newselmercorepresentable)

**Used by**  [`New.Selmer.TiltingLemma`](New.Selmer.md#newselmertiltinglemma)

## New.Selmer.TiltingLemma

[Source](../../GRH/src/New/Selmer/TiltingLemma.lean) · 218 lines in the indexed edition

```text
Part of: Tied conditions at new primes shrink Selmer groups (see New.Selmer.TwistTheorem).

Part of: One anticyclotomic twist makes all Selmer groups short (see New.Selmer.TwistForRows).

This file: Selmer groups cut by relations lie in Selmer groups with local conditions. Ties cost only
determinants along twists; a group no new prime shortens is short. `tilting`: generic members of
a pencil of linear maps have short kernels.
```

**Imports**  [`New.Selmer.LinePointPowers`](New.Selmer.md#newselmerlinepointpowers)

**Used by**  [`New.Selmer.TwistTheorem`](New.Selmer.md#newselmertwisttheorem), [`New.Selmer.ReciprocityLaw`](New.Selmer.md#newselmerreciprocitylaw), [`New.Selmer.TateTwistSteps`](New.Selmer.md#newselmertatetwiststeps)

## New.Selmer.TwistTheorem

[Source](../../GRH/src/New/Selmer/TwistTheorem.lean) · 184 lines in the indexed edition

```text
Tied conditions at new primes shrink Selmer groups. At new split primes a slope ties a cocycle's
value on tame inertia to its value at Frobenius, as the twist chosen later nearly imposes, and by
reciprocity a good prime and a generic slope shorten a long tied Selmer group, so boundedly many
primes make all these groups short. Lowering Selmer groups mod ℓ^n by new local conditions at
Chebotarev primes with trivial Frobenius is known. Related work: Fakhruddin–Khare–Patrikis, Relative
deformation theory and lifting irreducible Galois representations, 2021; Mazur–Rubin, Diophantine
stability, 2018; Darmon–Diamond–Taylor, Fermat's Last Theorem, 1995.

Part of: One anticyclotomic twist makes all Selmer groups short (see New.Selmer.TwistForRows).

This file: Boundedly many tied primes shorten Selmer groups; one anticyclotomic twist then does,
controlling L-values.
```

**Imports**  [`New.Selmer.RootsOfUnityPoints`](New.Selmer.md#newselmerrootsofunitypoints), [`Lib.GaloisRep.WeightCongruence.WeightCongruence`](Lib.GaloisRep.md#libgaloisrepweightcongruenceweightcongruence), [`New.Selmer.TiltingLemma`](New.Selmer.md#newselmertiltinglemma)

**Used by**  [`New.Selmer.RowBalanced`](New.Selmer.md#newselmerrowbalanced)

## New.Selmer.RowBalanced

[Source](../../GRH/src/New/Selmer/RowBalanced.lean) · 167 lines in the indexed edition

```text
Set-up for this proof: dictionaries between two encodings of the same objects.

Part of: Crystalline losses above ℓ are affordable (see New.Selmer.RibetElement).

Part of: One anticyclotomic twist makes all Selmer groups short (see New.Selmer.TwistForRows).

This file: Roots of unity give a tame class; lattices in columns read above ℓ. Local duality bounds
Ribet cocycles' distance from crystalline by the dual lattice's defect. Rows are balanced: local
conditions and mirror scalar within explicit bound.
```

**Imports**  [`New.Selmer.ValueFamilies`](New.Selmer.md#newselmervaluefamilies), [`New.Lift.ExponentTheorems`](New.Lift.md#newliftexponenttheorems), [`New.Selmer.CrystallineRank`](New.Selmer.md#newselmercrystallinerank), [`New.Selmer.TwistTheorem`](New.Selmer.md#newselmertwisttheorem)

**Used by**  [`New.Selmer.TwistForRows`](New.Selmer.md#newselmertwistforrows), [`New.Selmer.RibetElement`](New.Selmer.md#newselmerribetelement)

## New.Selmer.TwistForRows

[Source](../../GRH/src/New/Selmer/TwistForRows.lean) · 59 lines in the indexed edition

```text
One anticyclotomic twist makes all Selmer groups short. For finitely many irreducible blocks of Galois representations of lifts, one finite-order anticyclotomic twist ramified at new primes makes, for each of its first m powers, all Selmer groups modulo a given power of ℓ short and the ratios of twisted to untwisted Hecke values barely divisible by ℓ, which limits congruences. Twists of ℓ-power order at new primes that kill a Selmer group or keep L-values barely divisible are known. Related work: Mazur–Rubin, Diophantine stability, 2018; Kriz–Nordentoft, Horizontal p-adic L-functions, 2023; Hida, Non-vanishing modulo p of Hecke L-values, 2004.
```

**Imports**  [`New.Selmer.RowBalanced`](New.Selmer.md#newselmerrowbalanced)

**Used by**  [`New.Selmer.FitTwistsExist`](New.Selmer.md#newselmerfittwistsexist)

## New.Selmer.LabelledColumns

[Source](../../GRH/src/New/Selmer/LabelledColumns.lean) · 193 lines in the indexed edition

```text
Part of: Galois representations of theta lifts: irreducible block plus string (see
New.Selmer.RowsExist).

This file: Labelled representations are rows via tame inertia; quadratic inertia relation at twist
primes.
```

**Imports**  [`Lib.GaloisRep.LocalGlobal.LabelCompatibility`](Lib.GaloisRep.md#libgaloisreplocalgloballabelcompatibility), [`New.Selmer.ValueFamilies`](New.Selmer.md#newselmervaluefamilies), [`New.Selmer.HeckeStableSubspaces`](New.Selmer.md#newselmerheckestablesubspaces)

**Used by**  [`New.Selmer.RowsExist`](New.Selmer.md#newselmerrowsexist), [`New.Selmer.RibetElement`](New.Selmer.md#newselmerribetelement), [`New.Selmer.BaseLevelOfLabel`](New.Selmer.md#newselmerbaseleveloflabel)

## New.Selmer.RowsExist

[Source](../../GRH/src/New/Selmer/RowsExist.lean) · 76 lines in the indexed edition

```text
Set-up for this proof: general results applied to the objects of this proof.

Galois representations of theta lifts as an irreducible block plus a string. The Galois
representation of each eigenform in a space of theta lifts has the trace of a twisted block, with
the block in a finite set independent of the twist, plus a string of powers of the inverse
cyclotomic character, and the block-plus-string shape follows from the unramified theta
correspondence. Tame inertia at a level prime makes the block irreducible mod ℓ, as Ribet's method
needs, by the known device of metacyclic tame inertia, used here with two level primes to cover
every ℓ. Related work: Rallis, Langlands' functoriality and the Weil representation, 1982;
Khare–Larsen–Savin, Functoriality and the inverse Galois problem, 2008;
Arias-de-Reyna–Dieulefait–Shin–Wiese, Compatible systems of symplectic Galois representations III,
2015.

This file: A twist-free row gives traces of lifts; every good eigensystem has a row.
```

**Imports**  [`New.Filling.RowDimension`](New.Filling.md#newfillingrowdimension), [`New.Selmer.LabelledColumns`](New.Selmer.md#newselmerlabelledcolumns)

**Used by**  [`New.Selmer.FitTwistsExist`](New.Selmer.md#newselmerfittwistsexist)

## New.Selmer.ReciprocityLaw

[Source](../../GRH/src/New/Selmer/ReciprocityLaw.lean) · 192 lines in the indexed edition

```text
Part of: Triangular Taylor–Wiles primes controlling the even classes (see
New.Selmer.TrianglePrimes).

This file: A value of an even class vanishes if all its cyclic images vanish. Odd Kummer-type maps
with reciprocity law against even classes, primitive, with prescribed zeros.
```

**Imports**  [`Lib.Cyclotomic.OddSha.OddShaBound`](Lib.Cyclotomic.md#libcyclotomicoddshaoddshabound), [`New.Selmer.TiltingLemma`](New.Selmer.md#newselmertiltinglemma)

**Used by**  [`New.Selmer.TrianglePrimes`](New.Selmer.md#newselmertriangleprimes)

## New.Selmer.TrianglePrimes

[Source](../../GRH/src/New/Selmer/TrianglePrimes.lean) · 113 lines in the indexed edition

```text
Triangular Taylor–Wiles primes controlling the even classes. A count over the real subfield
gives reciprocity laws for even classes in Tate twists, and Taylor–Wiles primes, equally many at
every ℓ-power level, are chosen so that each new Frobenius kills the earlier laws but not the new
one, which lets the even classes be removed without any bound for them. Tame ramification governed
by Frobenius in the Kummer field of units and the inductive choice of primes at every level are
known. Related work: Gras–Munnier, Extensions cycliques T-totalement ramifiées, 1998;
Hajir–Maire–Ramakrishna, Tame Z/pZ-extensions with prescribed ramification, 2022; Taylor–Wiles,
Ring-theoretic properties of certain Hecke algebras, 1995; Darmon–Diamond–Taylor, Fermat's Last
Theorem (2.19), 1995; Dotto–Thorne, Residually reducible representations of rank 2, 2026.

This file: Taylor-Wiles primes in triangular form controlling the even classes.
```

**Imports**  [`New.Selmer.ReciprocityLaw`](New.Selmer.md#newselmerreciprocitylaw), [`Lib.Adelic.CuspForms.BaseLevel`](Lib.Adelic.md#libadeliccuspformsbaselevel)

**Used by**  [`New.Selmer.DenominatorBound`](New.Selmer.md#newselmerdenominatorbound)

## New.Selmer.RibetCramer

[Source](../../GRH/src/New/Selmer/RibetCramer.lean) · 77 lines in the indexed edition

```text
Part of: Ribet's method with congruent blocks and tied auxiliary primes (see
New.Selmer.RibetElement).

This file: Ribet's operator by Cramer's rule twice; normalising element; Amitsur for families.
```

**Imports**  [`Lib.General.LinearAlgebra.PartialDerivComm`](Lib.General.md#libgenerallinearalgebrapartialderivcomm)

**Used by**  [`New.Selmer.RibetFirstOrder`](New.Selmer.md#newselmerribetfirstorder)

## New.Selmer.RibetFirstOrder

[Source](../../GRH/src/New/Selmer/RibetFirstOrder.lean) · 243 lines in the indexed edition

```text
Part of: Ribet's method with congruent blocks and tied auxiliary primes (see
New.Selmer.RibetElement).

This file: Fitting ideal of one character contains ∏X_j times a polynomial with bounded
constant term. Abstract first-order Ribet lemma with congruent blocks, ties and Fitting ideal
bound.
```

**Imports**  [`New.Selmer.RibetCramer`](New.Selmer.md#newselmerribetcramer), [`New.Selmer.BlocksAndCocycles`](New.Selmer.md#newselmerblocksandcocycles), [`Lib.General.Algebra.BlockFittingBound`](Lib.General.md#libgeneralalgebrablockfittingbound)

**Used by**  [`New.Patching.OnePrimeTie`](New.Patching.md#newpatchingoneprimetie), [`New.Selmer.TateTwistSteps`](New.Selmer.md#newselmertatetwiststeps)

## New.Selmer.HeckeString

[Source](../../GRH/src/New/Selmer/HeckeString.lean) · 83 lines in the indexed edition

```text
Strings of roots of Hecke polynomials, from the eigenvalue 1 of a Galois representation.

Part of: Ties hold on forms and weak lifts do not move (see New.Patching.OnePrimeTie).

This file: Weak lifts: Hecke polynomial is the string times a factor integral after normalising.
```

**Imports**  [`New.Selmer.HeckeStableSubspaces`](New.Selmer.md#newselmerheckestablesubspaces)

**Used by**  [`New.Selmer.DenominatorBound`](New.Selmer.md#newselmerdenominatorbound)

## New.Selmer.CrystallineBound

[Source](../../GRH/src/New/Selmer/CrystallineBound.lean) · 71 lines in the indexed edition

```text
Part of: Crystalline losses above ℓ are affordable (see New.Selmer.RibetElement).

This file: Case analysis on ℓ bounding crystalline classes modulo those orthogonal to congruent
lattices.
```

**Imports**  [`New.Selmer.CrystallineRank`](New.Selmer.md#newselmercrystallinerank), [`New.Lift.ExponentTheorems`](New.Lift.md#newliftexponenttheorems)

**Used by**  [`New.Selmer.OnePlaceDefect`](New.Selmer.md#newselmeroneplacedefect)

## New.Selmer.OnePlaceDefect

[Source](../../GRH/src/New/Selmer/OnePlaceDefect.lean) · 82 lines in the indexed edition

```text
Part of: Crystalline losses above ℓ are affordable (see New.Selmer.RibetElement).

This file: Crystalline defect of the dual of a block at one place, by cases.
```

**Imports**  [`New.Selmer.CrystallineBound`](New.Selmer.md#newselmercrystallinebound)

**Used by**  [`New.Selmer.RibetElement`](New.Selmer.md#newselmerribetelement)

## New.Selmer.TateTwistSteps

[Source](../../GRH/src/New/Selmer/TateTwistSteps.lean) · 57 lines in the indexed edition

```text
Part of: Ribet's method with congruent blocks and tied auxiliary primes (see
New.Selmer.RibetElement).

This file: Cocycles in a Tate twist cost only local loss and odd classes.
```

**Imports**  [`New.Selmer.CrystallineRank`](New.Selmer.md#newselmercrystallinerank), [`New.Selmer.RibetFirstOrder`](New.Selmer.md#newselmerribetfirstorder), [`New.Selmer.TiltingLemma`](New.Selmer.md#newselmertiltinglemma)

**Used by**  [`New.Selmer.RibetElement`](New.Selmer.md#newselmerribetelement)

## New.Selmer.RibetElement

[Source](../../GRH/src/New/Selmer/RibetElement.lean) · 206 lines in the indexed edition

```text
Ribet's method with congruent blocks and tied auxiliary primes. In any rank the method gives a
Hecke element, polynomial in the tie parameters, that kills a determinant vanishing on lifts modulo
the ties, and on lifts it has no term below the product of all parameters, whose coefficient has
valuation bounded without the even classes. Fitting-ideal forms of Ribet's method are known for
distinct blocks in any rank and for congruent characters in rank 2. Related work:
Dasgupta–Kakde–Silliman–Wang, The residually indistinguishable case of Ribet's method for GL2, 2023;
Bellaïche–Chenevier, Families of Galois representations and Selmer groups, 2009; Urban, Selmer
groups and the Eisenstein–Klingen ideal, 2001.

Crystalline losses above ℓ are affordable. The torsion cocycles that Ribet's method produces in the
blocks of a lift's Galois representation need not reduce from crystalline ones, but local duality
and a case analysis on ℓ bound their total distance from the crystalline condition, over all blocks
and places above ℓ, by an explicit, affordable loss. It is known that torsion crystalline classes
can miss reductions of crystalline ones by a bounded defect that vanishes for small weights. Related
work: Sweeting, Bloch–Kato conjecture for four-dimensional symplectic representations, 2025;
Chang–Diamond, Extensions of rank one (φ,Γ)-modules, 2011; T. Liu, Torsion p-adic Galois
representations and a conjecture of Fontaine, 2007.

This file: Ribet's Hecke element for columns with ties; valuation at the lift within budget.
```

**Imports**  [`New.Selmer.LabelledColumns`](New.Selmer.md#newselmerlabelledcolumns), [`New.Selmer.OnePlaceDefect`](New.Selmer.md#newselmeroneplacedefect), [`New.Selmer.RowBalanced`](New.Selmer.md#newselmerrowbalanced), [`New.Selmer.TateTwistSteps`](New.Selmer.md#newselmertatetwiststeps), [`Lib.Cyclotomic.OddSha.OddShaBound`](Lib.Cyclotomic.md#libcyclotomicoddshaoddshabound)

**Used by**  [`New.Selmer.DenominatorBound`](New.Selmer.md#newselmerdenominatorbound)

## New.Selmer.BaseLevelOfLabel

[Source](../../GRH/src/New/Selmer/BaseLevelOfLabel.lean) · 71 lines in the indexed edition

```text
Set-up for this proof: records of the data and parameters of this proof, names for its objects.

This file: An auxiliary pair with apt labels c gives a `BaseLevel` of forms containing the image of
the idempotent of c.
```

**Imports**  [`Lib.LocalGL.TaylorWiles.HeckeAlgebra`](Lib.LocalGL.md#liblocalgltaylorwilesheckealgebra), [`New.Trace.LabelRigidity`](New.Trace.md#newtracelabelrigidity), [`New.Selmer.LabelledColumns`](New.Selmer.md#newselmerlabelledcolumns)

**Used by**  [`New.Selmer.DenominatorBound`](New.Selmer.md#newselmerdenominatorbound)

## New.Selmer.DenominatorBound

[Source](../../GRH/src/New/Selmer/DenominatorBound.lean) · 157 lines in the indexed edition

```text
Denominator of projection to lifts, without the even part. For a twist with short Selmer groups,
the ℓ-adic denominator of the projection to theta lifts, read by pairing integral forms with ones
orthogonal to non-lifts resembling lifts, is bounded by local losses, class number, level and odd
classes, while the even classes, where Vandiver's conjecture lives, cost nothing. Ribet-type bounds,
Taylor–Wiles primes in the residually reducible case and the mass formula case are known. Related
work: Dasgupta–Kakde–Silliman–Wang, The residually indistinguishable case of Ribet's method for GL2,
2023; Dotto–Thorne, Modularity of residually reducible representations of rank 2, 2026;
Martin–Wakatsuki, Mass formulas and Eisenstein congruences in higher rank, 2024.

This file: Denominator of projection to theta lifts bounded without the even classes.
```

**Imports**  [`New.Selmer.TrianglePrimes`](New.Selmer.md#newselmertriangleprimes), [`New.Patching.OnePrimeTie`](New.Patching.md#newpatchingoneprimetie), [`New.Selmer.HeckeString`](New.Selmer.md#newselmerheckestring), [`New.Selmer.RibetElement`](New.Selmer.md#newselmerribetelement), [`New.Selmer.BaseLevelOfLabel`](New.Selmer.md#newselmerbaseleveloflabel)

**Used by**  [`New.Selmer.FitTwistsExist`](New.Selmer.md#newselmerfittwistsexist)

## New.Selmer.FitTwistsExist

[Source](../../GRH/src/New/Selmer/FitTwistsExist.lean) · 55 lines in the indexed edition

```text
A twist with few congruences for each prime. For each prime ℓ and each identification of the
complex numbers with the algebraic closure of the ℓ-adic numbers there is a twist whose first m
powers have few congruences, and the denominators of projections to theta lifts and the divisibility
of ratios of Hecke values sum over all ℓ to at most `Data.B₀` per rank and dimension, resp. x^999
(`Data.IsFitFamily`). It is known that
denominators of projections to lifts give Selmer classes and that twisting lowers Selmer ranks.
Related work: Prasanna, Integrality of a ratio of Petersson norms, 2006 (after Ribet, 1976; Wiles);
Klosin, Congruences among modular forms on U(2,2) and the Bloch–Kato conjecture, 2009; Mazur–Rubin,
Ranks of twists of elliptic curves, 2010.

This file: Existence of twists, one per embedding, whose first m powers have few congruences.
```

**Imports**  [`New.Rows.RowVolume`](New.Rows.md#newrowsrowvolume), [`New.Selmer.TwistForRows`](New.Selmer.md#newselmertwistforrows), [`New.Selmer.RowsExist`](New.Selmer.md#newselmerrowsexist), [`New.Selmer.DenominatorBound`](New.Selmer.md#newselmerdenominatorbound)

**Used by**  [`New.Endgame.LongForms`](New.Endgame.md#newendgamelongforms)
