# Zeta endpoints

This standalone Lean 4.33.0 package combines the finite series estimates, Farey certificates and conditional odd-zeta receivers. From this directory run

```sh
lake exe cache get
lake build
```

```lean
import SimplifiedZeta

#check SimplifiedZeta.harmonic_error_at_weight
#check OddZetaBridge.momentDet_seven
#check ZetaSevenFarey.zeta7_denominator_ge_239
```

`harmonic_error_at_weight p N hN` bounds the difference between the real part of ζ(p + 2) and its first `N` terms by `1 / (N * (N + 1)^p)` when `hN : 1 ≤ N`. The two ζ(7) constructions also agree on their rational harmonic sums, moment determinants and circle energies.

The five-term Farey certificate proves that a rational representation of ζ(7) with positive denominator must have denominator at least 239. The irrationality theorems retain their analytic-provider or cofinal-certificate hypotheses.
