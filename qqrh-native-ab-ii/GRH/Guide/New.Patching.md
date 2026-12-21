# New.Patching

[All topics](README.md) · [RH entry](../../qqrh-part-a/QQRH_PartA/Combined.lean)

## New.Patching.OnePrime

[Source](../../GRH/src/New/Patching/OnePrime.lean) · 114 lines in the indexed edition

```text
Part of: Deformed trace at one auxiliary level bounds the denominator (see
New.Patching.OnePrimeTie).

This file: Transfer to finite GL_n of a line-stabiliser character factors through the determinant.
First-order deformation of the trace at one prime via logarithm and transfer, abstract ring form.
```

**Imports**  [`Lib.LocalGL.Iwahori.HeckeOnLineStabiliser`](Lib.LocalGL.md#liblocalgliwahoriheckeonlinestabiliser)

**Used by**  [`New.Patching.OnePrimeTie`](New.Patching.md#newpatchingoneprimetie)

## New.Patching.OnePrimeTie

[Source](../../GRH/src/New/Patching/OnePrimeTie.lean) · 286 lines in the indexed edition

```text
Deformed trace at one auxiliary level bounds the denominator. At one deep auxiliary level the
trace to the old level is deformed in parameters, one per prime, tying tame inertia to Frobenius,
and the top coefficient of Ribet's Hecke element, a polynomial in them, clears the denominator of
the projection to lifts up to a known factor. Auxiliary tame level and first-order derivatives in
diamond operators occur in the literature in other settings. Related work: Wiles, The Iwasawa
conjecture for totally real fields, 1990; Lecouturier, Mazur–Tate conjecture for prime conductor,
2019; Dotto–Thorne, Residually reducible representations of rank 2, 2026.

Ties hold on forms and weak lifts do not move. At a suitable Frobenius element the Hecke polynomial
of a weak lift (an eigenform whose normalised Galois representation has the eigenvalue 1 at every
element) is a full string of roots times a factor integral once normalised, and with the chain
lemma this gives, at each added prime, an integral operator on forms under which the tie of inertia
to Frobenius holds and weak lifts do not move. The chain lemma follows from the spherical unitary
dual and Jacquet modules. Related work: Tadić, Spherical unitary dual of GL(n), 1986; Casselman,
Unramified principal series of p-adic groups I, 1980; Clozel–Harris–Taylor, Automorphy for some
l-adic lifts (Lemma 3.1.3, §3.4), 2008.

This file: Tie at each new prime; top coefficient of Ribet's element clears the projection's
denominator.
```

**Imports**  [`New.Patching.OnePrime`](New.Patching.md#newpatchingoneprime), [`New.Selmer.RibetFirstOrder`](New.Selmer.md#newselmerribetfirstorder), [`Lib.GaloisRep.LocalGlobal.TypeFrobenius`](Lib.GaloisRep.md#libgaloisreplocalglobaltypefrobenius), [`Lib.LocalGL.TaylorWiles.AuxPlaceOperators`](Lib.LocalGL.md#liblocalgltaylorwilesauxplaceoperators)

**Used by**  [`New.Selmer.DenominatorBound`](New.Selmer.md#newselmerdenominatorbound)
