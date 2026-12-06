# Retained Beukers endpoints for the native zeta(3) spine

## Scope and evidence

`BeukersCutout.lean` defines the actual original integral family and its actual
zeta value in the `Zeta3Native` namespace. It contains no global axiom and no
irrationality assumption. Its `RetainedBeukersEndpoints` structure isolates
four precisely stated results from the original proof. The project assembly
may supply that structure as an explicitly classified Stage 1 external input.
That use remains visible in the final theorem's transitive axiom dependencies.

The file is prepared Lean 4.33 source, not a local compilation result. No Lean,
Lake, kernel audit, or hashing was run while preparing it. The original source
proofs were written for Lean 4.18. Reusing their mathematical statements does
not establish that their proof terms have been ported to Lean 4.33.

The immutable source reference is
[ahhwuhu/zeta_3_irrational at e8785315a01c8fbcddaa0fc03b3c8b29a61bc1f1](https://github.com/ahhwuhu/zeta_3_irrational/tree/e8785315a01c8fbcddaa0fc03b3c8b29a61bc1f1).
The definitions were inspected in the recovered copy under
`zeta3-original/Zeta3Irrational/`.

## Actual objects

The native definitions are:

\[
z=\sum_{k=0}^{\infty}\frac1{(k+1)^3},\qquad
D_n=\operatorname{lcm}(1,\ldots,n),
\]

\[
P_n(X)=\frac1{n!}\frac{d^n}{dX^n}\bigl(X^n(1-X)^n\bigr),
\]

\[
I_n=\int_{(0,1)^2}
\frac{-\log(xy)}{1-xy}\,P_n(x)P_n(y)\,dx\,dy.
\]

The Rodrigues expression deliberately preserves the upstream sign convention
`X ^ n * (1 - X) ^ n`; for example its degree-one polynomial is `1 - 2X`.
No identification with a differently normalized Legendre family is assumed.

The second definition is the original positive integral, with the original
coordinate ordering:

\[
I'_n=\int_{(0,1)^3}
\left(\frac{x(1-x)y(1-y)t(1-t)}{1-(1-xy)t}\right)^n
\frac{dt\,dx\,dy}{1-(1-xy)t}.
\]

The Lean tuple is `(t, x, y)` represented as `Real × Real × Real`, so the
denominator is exactly `1 - (1 - u.2.1 * u.2.2) * u.1`.

`denominator` is `Nat.lcmUpto`. The theorem
`denominator_eq_finset_lcm` identifies it with the original prefix-finset LCM.
`riemannZeta_three_eq` identifies `zetaThree` with Mathlib's complex
`riemannZeta 3`; `riemannZeta_three_re_eq` gives the real-part version. The
series bridge uses the same Mathlib proof pattern as the recovered native
`Zeta3Anchor.RiemannBridge` module and must still be checked in this package's
assigned worker run.

## Exact source cuts

| Native field | Original declaration | Exact retained content |
|---|---|---|
| `linear_int` | `Basic.lean`, `linear_int` | For each `n`, integer witnesses `a,b` with `D_n^3 I_n = a + b D_n^3 z`. |
| `integral_transfer` | `Basic.lean`, `JJ_eq_form` | `I_n = I'_n` for every `n`. |
| `positive` | `Basic.lean`, `JJ_pos` | `0 < I_n` for every `n`. |
| `upper_bound` | `Basic.lean`, `JJ_upper` | `I_n ≤ 2 (1/24)^n z` for every `n`. |

The integrality field is a pointwise restatement of the original existential
integer-valued functions: evaluate their witnesses at the same `n`.
It does not posit a stronger coefficient normalization.

The proved helper `RetainedBeukersEndpoints.cleared_integer_linear_form`
sets `A = b * D_n^3`, `B = a` and derives

\[
D_n^3 I_n=A z+B,\qquad A,B\in\mathbb Z.
\]

`upper_bound_normalized` only re-associates multiplication to
`I_n ≤ (2*z) * (1/24)^n`.

The final integer-contradiction spine needs the integrality, positivity and
upper-bound fields. The integral-transfer field records the analytic bridge
that gives the original positivity/upper-bound proofs their concrete meaning;
it is retained for Stage 2 source reassembly.

## What is cut out of the original tail

The retained fields occur before the PNT-dependent part of `Basic.lean`.
The first explicit PNT use is `ε_N_def_of_pi_alt`, followed by
`eventuallyN_of_le`, `fun1_tendsto_zero`, and the final irrationality theorem.
None of those four declarations is assumed by this interface.

In particular, this file does not assume:

- the conclusion `Irrational zetaThree`;
- a small nonzero integer linear form, its convergence to zero, or a gap
  already strong enough to imply irrationality;
- `D_n ≤ 3^n`, `D_n^3 ≤ 21^n`, ordinary PNT, or an AHVR endpoint;
- the sharper Beukers kernel bound or any improved decay rate.

The replacement prime/LCM bridge must independently supply enough growth
control to combine with the retained `1/24` bound. For example, an eventual
`D_n^3 ≤ 21^n` gives contraction `21/24`. The weaker bound `D_n ≤ 3^n`
alone would give `27/24` and is insufficient with this particular retained
kernel estimate.

## Can the retained source be replayed using only Mathlib?

Yes at the source-dependency level: the analytic/arithmetic prefix of
`Basic.lean` uses `Bound`, `LegendrePoly`, `LinearForm`, `Integral`, and `d`.
These supporting modules import Mathlib and one another. The PNT package is
needed by the discarded tail, not by the displayed retained proof arguments.
The standalone `Equality.lean` module is not part of this import closure.

This is nevertheless a substantial source port. The six full modules total
3,991 lines in the recovered source. Keeping the `Basic.lean` prefix through
`JJ_upper` and the full supporting files leaves about 3,817 lines before
further dependency pruning. That is a static size estimate, not a claim that
all these lines are indispensable.

The main work is the exact analytic transfer: integration by parts,
fractional-linear change of variables, integrability, and exchanging product
integrals. The arithmetic side also contains an older custom
`NormalizedGCDMonoid Nat` instance and older API usage that need review on
the native Mathlib pin. A successful old-toolchain proof does not settle
these compatibility obligations.

## Stage 2 reassembly order

1. Retain the concrete objects and the native zeta/LCM identifications now
   supplied by this file.
2. Rebuild the finite integer-polynomial and harmonic-denominator argument
   behind `linear_int`, using native LCM arithmetic and the project's existing
   finite-moment results where their definitions coincide.
3. Replay the exact double-to-triple integral transfer and its integrability
   lemmas. Keep the same Rodrigues orientation and tuple convention.
4. Derive positivity from the positive triple integral and positive-measure
   open cube.
5. Replay the original pointwise `1/24` kernel estimate and the mass identity
   at `n=0` to obtain the original upper bound.
6. Construct `RetainedBeukersEndpoints` from those native proofs and remove
   the temporary external instance. Keep the prime/LCM input as a separate
   dependency throughout so its replacement remains visible.

The original unconditional theorem remains in its original package. The
Stage 1 native theorem is conditional on the explicitly supplied retained
endpoints until their native reassembly and matching worker evidence exist.
