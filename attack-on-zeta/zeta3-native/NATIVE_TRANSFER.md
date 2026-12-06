# Native integrability for the three Beukers transfer integrands

Current status: **native work pass at source `4a5f574490b6b152e05d5fe4ef937970b5fd3abd`**.
Prepared from the kernel source verified at
`246379355f0059a0a0eb70da4a0f34bb32faec7c`.

## The replaced boundary

The three retained intermediate integrands used by `JJ_eq_form` previously
proved their own measurability and finite mass through coefficient expansions,
indicator integrals and separate applications of the base-mass identities.
Their integrability now follows from the native base-weight theorem already
used for the final Beukers moments.

For a measurable multiplier `f` and integrable weight `w`, the general theorem

```lean
Zeta3Native.WeightedKernel.integrable_mul_of_ae_norm_le
```

assumes only an almost-everywhere bound `norm(f x) <= C`. It dominates
`norm(f x * w x)` by `C * norm(w x)` and proves integrability. Neither factor
is assumed positive. The cube adapter bounds a continuous multiplier on the
compact closed cube and restricts that bound to the existing open cube.

| Preserved Beukers theorem | Native adapter |
| --- | --- |
| `integrableOn_JJ1` | A product of continuous polynomial evaluations times the base weight. |
| `integrableOn_JJ2` | A continuous polynomial times a power of the literal ratio in `[0,1]`, times the base weight. |
| `integrableOn_JJ3` | A continuous polynomial/complement-power multiplier times the base weight. |

Writing the cube coordinates as `(t,y,z)`, the sole additional ratio is

\[
D=1-(1-yz)t=(1-t)+yzt,\qquad
r=\frac{yzt(1-z)}{D}.
\]

Existing denominator positivity and the cube inequalities give `0 <= r <= 1`.
The second integrand is then identified exactly with
`P_n(y) * r^n * (1/D)`. The field normalization is performed only after the
denominator is proved nonzero on the cube.

## What remains unchanged

All three public theorem statements are textually unchanged. Every other
proof body in `Basic.lean` is unchanged from the verified kernel source. The
only extra import in that file supplies polynomial continuity. The weighted
kernel and literal cube modules receive additive helper lemmas.

At preparation, `Basic.lean` changes from 922 to 700 lines and the two helper
modules gain 85 lines in total. This removes all direct calls to
`JENN_eq_triple` and `J_ENN_rr` from `Basic.lean`. Their exact base-mass
calculation remains once in `BeukersKernel`; it is not assumed away.

The polynomial construction and coefficient integrality, the three integral
transfers, the Legendre integration identities, and the monomial evaluations
remain retained proofs. No existing inspected native moment or Euler
functional endpoint supplies those literal identifications by itself.

## Required native gate

`NativeWorkCheck` checks and audits the general multiplier theorem, the cube
adapters, the ratio bound and all three replaced integrability theorems. Each
must use only `propext`, `Classical.choice` and `Quot.sound`. The complete raw
soft-A endpoint and the original environment exclusions are checked again.

The completion marker for this additional cut is
`ZETA3_NATIVE_TRANSFER_INTEGRABILITY_CHECK_COMPLETE`.
The same changed Beukers source also feeds the separate sharp-route target.
No new axiom, placeholder, local Lean execution or final certification is
part of this source preparation.

## First observed attempt and prepared repair

Request `zeta3-native-transfer-20261206-e08-r1` at source
`53305836bc92a68b2f8bb0c1341a8a2545462ce8` finished with build exit 1.
The sole native-target error was the difference between the Pi application
`(f * w) x` and the explicit pointwise product expected by `norm_mul`.
The r2 candidate makes that expression explicit before rewriting. Its theorem
statement and domination argument are unchanged. The additional normalization
adds one line to the helper count reported at initial preparation.
The exact failed request remains in its immutable evidence record.
## Verified repair and complete raw closure

Request `zeta3-native-transfer-20261206-e08-r2` at source
`4a5f574490b6b152e05d5fe4ef937970b5fd3abd` finished with native build exit 0
at `2026-12-06T20:48:28.694895+00:00`. Run `47699611492`, job `146240468518`
recorded actual builds of the changed kernels, Basic and all downstream raw
receiver/soft-A checks. It printed the transfer completion marker and all
five prior markers. All nine additional multiplier/cube/transfer endpoints
printed only `propext`, `Classical.choice` and `Quot.sound`.
The complete closed raw endpoints retained exactly `Zeta3Native.SoftA.AHVRPNT`
in addition to those three standard axioms. The original environment exclusion
gates completed. Exact evidence is in
[evidence/zeta3-native-transfer-20261206-e08-r2.json](evidence/zeta3-native-transfer-20261206-e08-r2.json).
This work pass verifies the additional analytic cut and the complete raw chain;
it is not final certification or an unconditional AHVR provider result.
