# Ramanujan equivalence provider

This isolated package compiles the first top-down equivalence target:

```lean
AttackOnRamanujan.RAMANUJAN_IFF_KUZNETSOV_ENERGY_SUBEXPONENTIAL
```

Canonical consumer source:

```text
randogelist/attack-on-ramanujan/EquivalenceEndpoint/RamanujanEquivalence.lean
```

The theorem states that fixed-prime Ramanujan exponent zero is equivalent to
subexponential cumulative Kuznetsov energy, assuming the exact two-sided
Kuznetsov exponent bridge.

A successful native Test build establishes only a provider work pass for this
abstract equivalence declaration. It does not construct the actual Kuznetsov
bridge, certify axioms, or prove Ramanujan unconditionally.

Build target:

```text
+RamanujanEquivalence:leanArts
```
