# Odd zeta from a fixed pair of derivative tails

For a fixed integer $k\ge 1$ consider the ordinary numerical derivatives at $2k+1$ and $-2k$. The paper and the source define two subfields of $\mathbb C$.

| Lean definition | Generators over $\mathbb Q$ |
|---|---|
| `OZDI.FixedPair.tailField k u v` | Positive-side derivatives from order $u$ and negative-side derivatives from order $\max(1,v)$ |
| `OZDI.FixedPair.referenceField k` | All positive-side derivatives, $\pi^2$, $\gamma+\log(2\pi)$ and every $\zeta(2j+1)$ for $j\ge1$ |

The [main module](OZDI_FIXED_PAIR_RECOVERY/main.lean) states equality with both the complete pair field and the reference field. For proof details see the [paper, especially §8](../DAI/OZDI_FIXED_PAIR_RECOVERY.md) and [evidence register](../DAI/OZDI_FIXED_PAIR_RECOVERY_B-TIER.txt).

## Numerical endpoints in `OZDI.FixedPair`

| Declaration | Conclusion |
|---|---|
| `OZDI_FIXED_PAIR_RECOVERY` | Both field equalities for all cutoffs |
| `pi_sq_mem_tail` | Direct recovery of $\pi^2$ for every $k\ge1$ |
| `odd_zeta_mem_tail` | Each odd zeta value above the pole belongs to each pair of tails |
| `finite_deletion` | Deleting arbitrary finite sets of raw orders leaves the same field |
| `three_neg_two` | The direct formula at $3$ and $-2$, using Mathlib's `iteratedDeriv` and `riemannZeta` |
| `finite_order`, `finite_block` | An existential finite upper order, also for each prescribed finite set of targets |

## Proof structure

1. [Descent](OZDI_FIXED_PAIR_RECOVERY/Spine/Descent.lean) turns a field automorphism fixing the two tails into a pair of finite polynomial changes.
2. [Product](OZDI_FIXED_PAIR_RECOVERY/Spine/Product.lean) derives a cleared analytic identity and transports its derivatives one coefficient at a time. [Grid](OZDI_FIXED_PAIR_RECOVERY/Spine/Grid.lean) uses uniqueness on the complement of a finite set and the trivial zeros on two integer progressions to eliminate both changes.
3. [Unit](OZDI_FIXED_PAIR_RECOVERY/Spine/Unit.lean) uses Euler's product to identify the coefficients of the logarithm of $(2\pi)^z\Gamma(1-z)$. [Stabilizer](OZDI_FIXED_PAIR_RECOVERY/Spine/Stabilizer.lean) identifies precisely which automorphisms fix those coefficients. [Fixed](OZDI_FIXED_PAIR_RECOVERY/Spine/Fixed.lean) descends the resulting invariance to membership in each subfield.

The separate [recurrence lemma](OZDI_FIXED_PAIR_RECOVERY/Spine/Recurrence.lean) explains a conditional route through `TaylorInput`. The main theorem uses the Euler product proof and does not take this hypothesis.

The target is `+OZDI_FIXED_PAIR_RECOVERY.main:leanArts`, with Lean 4.33.0 and the repository's native Mathlib foundation. The register records source-specific native evidence. The quantitative rank theorem and the extensions to other reflection pairs in the paper have separate proof scopes. The package makes no assertion of algebraic independence of the odd values or of an effective order bound.
