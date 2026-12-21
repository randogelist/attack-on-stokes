# New.Trace

[All topics](README.md) · [RH entry](../../qqrh-part-a/QQRH_PartA/Combined.lean)

## New.Trace.BadShare

[Source](../../GRH/src/New/Trace/BadShare.lean) · 118 lines in the indexed edition

```text
Bad types have small share in the regular representation. For a product of groups GL_r(F_q),
types that are not good have share at most a multiple of 1/q per factor plus a term decaying
exponentially in the number of factors. This is a standard computation of Plancherel shares from
Green's degree formula and counts of squarefree and primitive polynomials over F_q, followed by a
union bound over the factors. Related work: Green, The characters of the finite general linear
groups, 1955; Dudko, Plancherel measures for GL(n,q), arXiv 0806.1345, 2008; Lidl–Niederreiter,
Finite Fields, ch. 3, 1983.

Good types and cubic twists of cuspidal characters. For r = 3, 9, 27, … and q ≡ 1 mod 9, a cuspidal
character of GL_r(F_q) from a faithful character of F_{q^r}^× has a cubic twist of the same kind
that avoids two given ones and agrees with it off irreducible characteristic polynomials. The twist
claim holds because cuspidal characters vanish off powers of irreducible polynomials by Green's
character table and the determinant is a cube for proper powers, and the rest is finite-field
counting. Related work: Green, The characters of the finite general linear groups, 1955;
Lidl–Niederreiter, Finite Fields, ch. 2–3, 1983.

This file: The bound `bad_share_le` for the share of bad types. Primitive labels: stable under
scaling of roots; norm of a generator generates. A
primitive cuspidal character has a cubic twist agreeing off irreducible characteristic
polynomials.
```

**Imports**  [`Lib.General.Groups.CentralConvolution`](Lib.General.md#libgeneralgroupscentralconvolution)

**Used by**  [`New.Seesaw.IndexTypes`](New.Seesaw.md#newseesawindextypes), [`New.Filling.Moments`](New.Filling.md#newfillingmoments)

## New.Trace.GoodIdempotent

[Source](../../GRH/src/New/Trace/GoodIdempotent.lean) · 169 lines in the indexed edition

```text
Set-up for this proof: records of the data and parameters of this proof, names for its objects.

Set-up for this proof: general results applied to the objects of this proof.

This file: Spaces Y_j, W_j, ideles, levels, rows, auxiliary pairs on the proof's data. Signs and
weight gaps of the data; cusp kernel and finite-dimensionality instances.
```

**Imports**  [`New.Seesaw.FramesForY`](New.Seesaw.md#newseesawframesfory), [`New.Exchange.GridParameters`](New.Exchange.md#newexchangegridparameters), [`New.Columns.ColumnDefs`](New.Columns.md#newcolumnscolumndefs)

**Used by**  [`New.Exchange.SteepParameters`](New.Exchange.md#newexchangesteepparameters), [`New.Exchange.AlgebraicPartDefs`](New.Exchange.md#newexchangealgebraicpartdefs), [`New.Rows.LineCoordinates`](New.Rows.md#newrowslinecoordinates), [`New.Columns.ChainValuation`](New.Columns.md#newcolumnschainvaluation)

## New.Trace.LabelRigidity

[Source](../../GRH/src/New/Trace/LabelRigidity.lean) · 49 lines in the indexed edition

```text
Set-up for this proof: dictionaries between two encodings of the same objects.

Part of: Good forms on different unitary groups have equal traces (see New.Trace.GoodFormTransfer).

This file: A Hecke eigensystem meets at most one primitive cuspidal type at a chosen place.
```

**Imports**  [`New.GaloisRep.LabelUniqueness`](New.GaloisRep.md#newgaloisreplabeluniqueness), [`New.Exchange.ChainNorms`](New.Exchange.md#newexchangechainnorms)

**Used by**  [`New.Trace.GoodFormTransfer`](New.Trace.md#newtracegoodformtransfer), [`New.Seesaw.UnfoldingStages`](New.Seesaw.md#newseesawunfoldingstages), [`New.Selmer.BaseLevelOfLabel`](New.Selmer.md#newselmerbaseleveloflabel)

## New.Trace.GoodFormTransfer

[Source](../../GRH/src/New/Trace/GoodFormTransfer.lean) · 111 lines in the indexed edition

```text
Good forms on different unitary groups have equal traces. On the unitary groups U(Y₀) of the
rows and U(W_j), the sources of the single lifts, a Hecke eigensystem admits at most one primitive
cuspidal type at a given prime above g, so good forms on these groups have equal Hecke traces,
determinants, dimension and eigensystems. Transfer between inner forms for representations
supercuspidal at two split places, multiplicity one and unicity of depth-zero types are known, and
equal Hecke traces follow by a simple trace formula. Related work: Harris–Labesse, Conditional base
change for unitary groups, 2004; Labesse, Changement de base CM et séries discrètes, 2011; Latham,
Unicity of types for depth-zero supercuspidal representations, 2017.
```

**Imports**  [`New.Trace.LabelRigidity`](New.Trace.md#newtracelabelrigidity)

**Used by**  [`New.Rows.RowVolume`](New.Rows.md#newrowsrowvolume), [`New.Filling.RowDimension`](New.Filling.md#newfillingrowdimension)
