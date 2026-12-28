# Peng’s Problem 3.4

For a finitely supported nonnegative sequence, [Peng’s equation (3.13)](https://arxiv.org/pdf/2606.27606#page=7)
asks whether $C \le 2 A E_3$. The [finite sums](Lean/PengCore.lean) use the
[Left to Solve formulation](https://lefttosolve.com/p/arxiv-2606.27606).
**The unrestricted factor 2 remains open.**

## Exact factor 2 for a class of sequences

Set $U_n=n^{5/3}x_n$. Let $P$ be the total decreases of $U$ and $M$ its
total increases, starting at $U_1$ and including the last drop to zero.
If $400M \le P$, the [variation theorem](Lean/Variation.lean) gives

$$
2 A E_3 - C \ge \frac{P^3}{100}.
$$

This includes every nonincreasing $U$, with no bound on the size of the
finite support. For example, on every nonempty truncation of $x_n=n^{-5/3}$,
[the deficit is at least $3/20$](Lean/Strict.lean).
The [standalone proof](Lean/standalone/PengCritical.lean) needs only Mathlib.

## Conditional results

| Scope | Lean declaration | Remaining premise |
|---|---|---|
| Factor 2.00069 for every finitely supported nonnegative sequence | [`Peng.Fourier.peng_200069`](Lean/FourierCertificate.lean) | [`CompactScalar`](Lean/FourierTail.lean) requires nonnegativity on a bounded region. The [Arb check](Lean/arb.log) passed externally. The Lean proof of this premise is open. |
| Factor 2 for at most 103 positive terms | [`Peng.Support.support103_of_plans`](Lean/Support.lean) | `Plans103` requires an edge certificate and a funded plan for each eligible support. The general construction remains open in Lean. |

## Recorded verification

The [Lean 4.33.1 build log](Lean/build.log) records all 40 modules passing.
The [audit](Lean/Audit.lean) reports 28 axiom lists and the
[standalone log](Lean/standalone/PengCritical.log) reports 14. They contain
only `propext`, `Classical.choice` and `Quot.sound`.

The published modules, replay driver and standalone proof match the files
retained from the local build byte for byte. These logs document that build.
No new repository CI run or final certification is claimed.
See the [Lean project](Lean/README.md) for the full statements, dependency
pins and replay instructions, and the [original manifest](Lean/SHA256SUMS.txt)
for the package contents.
