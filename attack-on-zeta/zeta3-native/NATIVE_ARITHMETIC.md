# Native polynomial, slice-continuity and LCM proof cuts

Status: **both complete routes passed at source
`8165544d90638002991e22f137e5bada1bf8d7d9`**.
The native arithmetic job `146254276305` and sharp job `146254276320` in run
`47703997727` both recorded native build exit 0. Exact records are
[native](evidence/zeta3-native-arithmetic-20261206-e08-r2.json) and
[sharp](evidence/zeta3-sharp-arithmetic-20261206-e08-r2.json).
The first full sharp route had already passed at source
`c5d486b73fce46949df708ea075482508e9b2119`; the current pair verifies these
subsequent shared Beukers changes through both complete endpoints.

## Integer coefficients without the binomial expansion

The new `IntegerRodrigues` module defines the integer polynomial

\[
Q_n=\operatorname{hasseDeriv}_n\bigl(X^n(1-X)^n\bigr)\in\mathbb Z[X].
\]

It proves that Hasse differentiation commutes with the integer-to-real
coefficient map, identifies the factorial-normalized ordinary derivative
with the Hasse derivative, bounds the degree by n, and reconstructs the
range(n+1) coefficient sum. The exact existing `shiftedLegendre_eq_int_poly`
statement then takes its integer witness from `Q_n.coeff`.

This is a proof of equality with the original Rodrigues polynomial. It does
not substitute an unconstrained new polynomial or assume a coefficient formula.
The helper imports only `Mathlib.Algebra.Polynomial.HasseDeriv` and
`Mathlib.Data.Real.Basic`. No analytic, AHVR or retained Beukers source is
imported by this algebraic producer.

## Three fixed-slice compact integrability proofs

The source proofs `eq1_integrableOn_aux1`, `eq1_integrableOn_aux2` and
`eq3_integrableOn_aux` previously expanded the shifted Legendre polynomial
just to prove continuity. The replacements use `Polynomial.continuous`
directly. For each fixed z in (0,1), they prove on the closed unit square

\[
1-(1-xy)z\ge 1-z>0.
\]

The literal rational integrands are therefore continuous on that compact
square, integrable there, and integrable after restriction to the open square.
These are proofs for every fixed z, with the original measures and statements;
they do not infer a fixed-slice result from whole-cube almost-everywhere data.
Together with the Hasse coefficient bridge, these replacements remove the
explicit binomial expansion from the selected Beukers proof dependencies.

## Direct finite-LCM clearing

The retained denominator `d (Finset.Icc 1 r)` and the native denominator are
literally the same finite LCM. `Finset.dvd_lcm` and
`pow_dvd_pow_of_dvd` now provide the cubic clearing in `J_rr_linear` and
quadratic clearing in `J_rs_linear`. The off-diagonal r-s factor is handled
by the same explicit positive-index membership argument.

The literal monomial evaluations, their casts, and the finite contraction
into the integer linear form remain unchanged. The old d-square/d-cube
compatibility declarations remain in their source module, but the selected
linear-form proof no longer calls them.

## Exact worker checks

The native arithmetic target imports `HasseWorkCheck`, which includes the
complete raw `NativeWorkCheck`. It audits the new coefficient bridges,
the three fixed-slice proofs, both monomial clearing theorems, and the actual
cleared integer form. These bridge theorems must use only `propext`,
`Classical.choice` and `Quot.sound`.

The additional dependency traversal follows declaration types and bodies
transitively and rejects the removed binomial-expansion and denominator-power
proof edges. Missing declarations are errors. Compatibility declarations may
remain in the imported environment; successful traversal must establish that
the actual selected endpoint does not depend on them.

The separate complete sharp target checks the same changed Beukers producer
under the actual sharp AHVRPNT route. The closed raw endpoint must retain only
`Zeta3Native.SoftA.AHVRPNT` beyond the standard three axioms; the closed sharp
endpoint must retain only
`LanglandsAssembly.AHVRPNTSharpCutoff.ahvrpntUnconditional` beyond them.
Neither target permits `sorryAx` or another project assumption in the selected
endpoint's dependency list.

All execution and kernel inspection occur only on the assigned native worker.
Prepared source is not proof evidence; a native work pass is not final
certification, historical-provider closure, database admission or binary publication.

## Remaining mathematical source

These cuts replace coefficient integrality, incidental expansion-based
continuity, and denominator clearing. The retained Rodrigues integration by
parts, Mobius substitution, literal double/triple-integral identity, monomial
integral evaluation and base mass remain theorem bodies. The broader sequence
of possible replacements is recorded in [NATIVE_NEXT.md](NATIVE_NEXT.md).

Successful immutable requests: `zeta3-native-arithmetic-20261206-e08-r2` for
`+OddZetaConditional.Zeta3Native.NativeArithmeticWorkCheck:leanArts`, and
`zeta3-sharp-arithmetic-20261206-e08-r2` for
`+OddZetaConditional.Zeta3Native.SharpSoftAWorkCheck:leanArts`.

## First observed attempt and normalization repair

Both r1 requests at source `c97720ef319ccbe5643e26e4b6066a6d1b235cef`
finished with build exit 1. The single shared error was a function-level
factorial product left unapplied in `hasseDeriv_eq_normalized_iterate`.
The repair binds the actual function equality, changes its applied form to
`n.factorial • hasseDeriv n p = derivative^[n] p`, and only then simplifies
scalar multiplication. Public statements and assumptions are unchanged.
The sharp job also built the changed LinearForm module successfully.
The repaired r2 source passed both complete targets. The native job freshly built
IntegerRodrigues, LegendrePoly, Basic and all three native check modules,
completed the two dependency-root markers and all eight final native markers,
and printed standard-only axioms for every new bridge. The sharp job rebuilt
its complete assembly and confirmed the same sole sharp input axiom.

## Observed proof-dependency cut

The assigned worker completed both actual dependency traversals:
`Zeta3Native.beukersEndpoints` and
`Zeta3Native.NativeAHVR.irrational_of_rawCharacterEstimate`.
The following five declarations were absent from both transitive type/value
closures: `Zeta3Beukers.shiftedLegendre_eq_sum`,
`Zeta3Beukers.Finsum_iterate_deriv`, `Zeta3Beukers.d_sq'`,
`Zeta3Beukers.d_cube'`, and `Zeta3Beukers.d_pow`.
The full-import-data guard, missing-declaration rejection and standard-axiom
checks all completed. This is a checked proof-edge removal; the unused
compatibility declarations remain in their original modules.
