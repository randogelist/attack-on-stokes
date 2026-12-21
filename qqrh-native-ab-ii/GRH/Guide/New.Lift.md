# New.Lift

[All topics](README.md) · [RH entry](../../qqrh-part-a/QQRH_PartA/Combined.lean)

## New.Lift.CupProductBound

[Source](../../GRH/src/New/Lift/CupProductBound.lean) · 119 lines in the indexed edition

```text
Part of: Cokernel bounds and vanishing cup products for Kisin modules (see New.Lift.LongGap).

This file: a cup product of crystalline cocycles is a coboundary if they have lifts to
W(C^♭)-coefficients whose Galois and Frobenius differences pair into W(𝔪^♭).
```

**Imports**  [`Lib.PadicHodge.BlochKato.BlochKato`](Lib.PadicHodge.md#libpadichodgeblochkatoblochkato)

**Used by**  [`New.Lift.CokernelKillers`](New.Lift.md#newliftcokernelkillers)

## New.Lift.ExponentLattices

[Source](../../GRH/src/New/Lift/ExponentLattices.lean) · 253 lines in the indexed edition

```text
Part of: Cokernel bounds and vanishing cup products for Kisin modules (see New.Lift.LongGap).

Part of: Kisin lattice (Breuil–Kisin module) of a crystalline lattice (known result; see
Lib.PadicHodge.WachKisin.PeriodMatrixFrame).

This file: Lattices with prescribed exponents at each E_a, cost of Galois steps, retraction API.
```

**Imports**  [`Lib.PadicHodge.WachGamma.GaloisOnFrames`](Lib.PadicHodge.md#libpadichodgewachgammagaloisonframes)

**Used by**  [`New.Lift.HodgeExpansion`](New.Lift.md#newlifthodgeexpansion)

## New.Lift.HodgeExpansion

[Source](../../GRH/src/New/Lift/HodgeExpansion.lean) · 203 lines in the indexed edition

```text
Part of: Cokernel bounds and vanishing cup products for Kisin modules (see New.Lift.LongGap).

This file: Galois operators (g-1)/zτ deepen Kisin module elements at explicit cost in p. Exponent
lattices: Frobenius shift, standard exponents give Frobenius pullbacks, exponents add under
pairings.
```

**Imports**  [`New.Lift.ExponentLattices`](New.Lift.md#newliftexponentlattices)

**Used by**  [`New.Lift.CokernelKillers`](New.Lift.md#newliftcokernelkillers)

## New.Lift.CokernelKillers

[Source](../../GRH/src/New/Lift/CokernelKillers.lean) · 197 lines in the indexed edition

```text
Part of: Cokernel bounds and vanishing cup products for Kisin modules (see New.Lift.LongGap).

This file: Low and far weight windows, gap condition, sum of valuations over two intervals.
Annihilators p^κ E^s of cokernels of Kisin modules on crystalline extensions. S ⊂ A_inf is the
power series ring of the Kummer chart, z its variable, E = z^e·(unit) + p; a letter is a unit of
the field with p^f elements (`Lift.KummerChart.Letter`).
```

**Imports**  [`New.Lift.CupProductBound`](New.Lift.md#newliftcupproductbound), [`New.Lift.HodgeExpansion`](New.Lift.md#newlifthodgeexpansion)

**Used by**  [`New.Lift.LongGap`](New.Lift.md#newliftlonggap)

## New.Lift.LongGap

[Source](../../GRH/src/New/Lift/LongGap.lean) · 481 lines in the indexed edition

```text
Cokernel bounds and vanishing cup products for Kisin modules. Explicit powers of p
(ℓ in the Selmer bound) and of the
Eisenstein polynomial kill cokernels of Kisin modules on crystalline extensions, Galois operators
give divisibility at a known cost, and a walk along Frobenius orbits makes cup products of
crystalline classes vanish up to powers of ℓ; these tools bound the loss above ℓ in the Selmer
bound. Zero cokernel for weights of one sign, cup products via Ext, and torsion bounds by Sen
operators are known. Related work: Čoupek–Gazaki–Marmora, Exactness property of Breuil–Kisin
functors and Bloch–Kato Selmer groups, 2026; Gao–Liu, Integral Sen theory and integral Hodge
filtration, 2024; Chang–Diamond, Extensions of rank one (φ,Γ)-modules and crystalline
representations, 2011.

Part of: Length bound for crystalline classes with few low weights (see New.Lift.ExponentTheorems).

This file: Points, strictness, safe pairs and the walk along Frobenius orbits killing cup products.
Gap step: an explicit power kills cup products absent small negative weights. Long gap lemma: a deep
point from one coefficient of the E-expansion.
```

**Imports**  [`New.Lift.CokernelKillers`](New.Lift.md#newliftcokernelkillers)

**Used by**  [`New.Lift.SparseThickLetters`](New.Lift.md#newliftsparsethickletters), [`New.Lift.FewLowJumps`](New.Lift.md#newliftfewlowjumps)

## New.Lift.SparseThickLetters

[Source](../../GRH/src/New/Lift/SparseThickLetters.lean) · 272 lines in the indexed edition

```text
Rank-free exponents for crystalline classes at large weights. For crystalline lattices with
weights in short windows near 0 and near large weights (no small negative weight, two sizes, or
sparse large weights), an explicit power of p (ℓ in the Selmer bound),
independent of the rank, makes crystalline classes
cup to zero with those of congruent dual lattices, which bounds the loss above ℓ in the Selmer
bound. The question, the case of small weights and a rank-free factorial torsion bound by Sen
operators are known. Related work: Gao–Liu, Integral filtered Sen theory and applications, 2024;
Iovita–Marmora, Continuity of the finite Bloch–Kato cohomology, 2015; Y. Min, Congruences of first
syntomic cohomology groups, 2026.

Part of: Tame types: exponent independent of the ramification index (see New.Lift.ExponentTheorems).

This file: Polynomial in tame generator kills cokernel of Kisin modules independently of
ramification index. Kummer chart of a tame extension of Q_p with a generator of tame inertia.
Rank-free exponents killing cup products for two sizes and sparse thick letters.
```

**Imports**  [`New.Lift.LongGap`](New.Lift.md#newliftlonggap)

**Used by**  [`New.Lift.ExponentTheorems`](New.Lift.md#newliftexponenttheorems)

## New.Lift.FewLowJumps

[Source](../../GRH/src/New/Lift/FewLowJumps.lean) · 159 lines in the indexed edition

```text
Part of: Length bound for crystalline classes with few low weights (see
New.Lift.ExponentTheorems).

This file: Colength bound for constants lifting to deep points; cup products vanish on that
submodule.
```

**Imports**  [`New.Lift.LongGap`](New.Lift.md#newliftlonggap)

**Used by**  [`New.Lift.ExponentTheorems`](New.Lift.md#newliftexponenttheorems)

## New.Lift.ExponentTheorems

[Source](../../GRH/src/New/Lift/ExponentTheorems.lean) · 118 lines in the indexed edition

```text
(In the statements a jump is a Hodge–Tate weight, and Z_f the crystalline cocycles.) An exponent
independent of the ramification index for tame types. Over Q_ℓ, for potentially
crystalline lattices of tame inertial type with weights in two windows small against ℓ, a power of ℓ
makes Bloch–Kato classes cup to zero with those of congruent dual lattices, and the exponent, used
in the Selmer bound, depends on the sizes of the types and windows, not on the ramification index.
Small ramification, the tame potentially Barsotti–Tate case, and Kisin modules with descent data for
generic tame types are known. Related work: Iovita–Marmora, Continuity of the finite Bloch–Kato
cohomology, 2015; Nekovář, Compatibility of arithmetic and algebraic local constants II, 2018; Le–Le
Hung–Levin–Morra, Local models for Galois deformation rings, 2023.

Length bound for crystalline classes with few low weights. Over unramified ℓ-adic fields, if ℓ
divides no non-zero integer near 0 or the large weights, crystalline classes modulo those cupping to
zero with congruent dual lattices have length O(large weight/ℓ) per low weight plus O(rank × window
width), and length zero when there are no small negative weights; this bounds the loss above ℓ in
the Selmer bound. The absence of loss for weights below ℓ−1, exact Breuil–Kisin sequences for
weights of one sign, and torsion located by weights modulo ℓ are known. Related work:
Iovita–Marmora, Continuity of the finite Bloch–Kato cohomology, 2015; Čoupek–Gazaki–Marmora,
Exactness of Breuil–Kisin functors, 2026; Gao–Liu, Integral filtered Sen theory and applications,
2024.

This file: Final exponent and length bounds for crystalline classes against congruent dual
lattices. The prime ℓ of this comment is p in the code.
```

**Imports**  [`Lib.PadicHodge.Crystalline.GoodCriterion`](Lib.PadicHodge.md#libpadichodgecrystallinegoodcriterion), [`New.Lift.SparseThickLetters`](New.Lift.md#newliftsparsethickletters), [`New.Lift.FewLowJumps`](New.Lift.md#newliftfewlowjumps)

**Used by**  [`New.Selmer.RowBalanced`](New.Selmer.md#newselmerrowbalanced), [`New.Selmer.CrystallineBound`](New.Selmer.md#newselmercrystallinebound)
