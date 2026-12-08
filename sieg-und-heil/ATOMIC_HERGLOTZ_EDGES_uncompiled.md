# Atomic Herglotz master edge batch — UNCOMPILED

Preparation baseline: `433de18dfdd5d5205dc1ce8e251592389beab93e`. All new Lean modules carry
`_uncompiled.lean`. No existing source or canonical endpoint is modified.
No Lean, Lake, kernel audit, native request or evidence promotion.

## New analytic encoding

For an arbitrary real sequence x, set

    w_m = (1/2)^m,
    c(x) = exp(x)/(1+exp(x)),
    a_m = w_m c(x_m),
    H_x(z) = sum_{m>=0} a_m/(m-z), Im(z)>0.

Each mass is positive and bounded by w_m; the total mass is at most 2.
On each region Im(z)>delta>0 the series is dominated by w_m/delta,
so it is holomorphic and its imaginary part is nonnegative.

The recovery identity uses the interior Poisson probes

    P_m(y) = y Im H_x(m+i y)
           = sum_n a_n y^2 / ((n-m)^2+y^2).

All other integer sites are at least one away. Thus

    0 <= P_m(y)-a_m <= 2 y^2.

This estimate is uniform over the raw real sequence, even if its coordinates
are unbounded. It lets us pass to the interior profile limit first, then
make y small. Since a_m/w_m lies in (0,1), logit recovers x_m.

Coordinatewise convergence iff pointwise interior Herglotz convergence.
No original interpolation, uniform global tail, or real-axis boundary value
is used. The existing finite Poisson residue theorem is a dependency; it is
also uncompiled. The new normal convergence and Tannery imports were
identified by static reading of upstream pinned Mathlib source
(db584cd6d46c92f209a44c0f1c829460d327499d); availability in the native cutout
and proof elaboration require the native work check.

## Integrated edge

The repaired four-root GP data use the existing complete zero presentation
and approximate sharp task data; V34 supplies the affine arithmetic candidate.
The new Herglotz carrier is constructed, not passed as an existence premise.

    repaired AHVR master
    <-> repaired GP
    <-> HVR moments
    <-> derived BKQR
    <-> constructed atomic interior Herglotz.

    repaired scalar defect -> 0
    <-> constructed atomic interior Herglotz convergence
    -> all six challengers.

Important: the atomic face is a new nonlinear, coordinate-faithful
representation. It is not the original completed-L Herglotz function,
the original linear Kronecker interpolation face, a proof of the required
convergence, or a transfer of vanishing between independent sectors.
The zero and one-point presentations remain explicit and their existence
is not asserted. All imported candidates retain their source-only status.

## Future native checks

    +MasterPackage.AtomicHerglotzEncoding_uncompiled:leanArts
    +MasterPackage.AtomicHerglotzMasterEdges_uncompiled:leanArts
    +MasterPackage.AtomicHerglotzAudit_uncompiled:leanArts

No new axiom, sorry or admit declaration. No audit output or proof pass is
claimed.
