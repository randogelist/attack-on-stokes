# Checked raw format for the Collatz constructive closure

## Exact target

```text
package: attack-on-collatz
target:  +AttackOnCollatz.CertificateClosureCheckers:leanArts
root:    AttackOnCollatz.COLLATZ_A_TIER_CHECKED_RAW_CONSTRUCTIVE_CLOSURE
```

This module is a data-oriented front door layered over the proof-carrying
certificate closure. It does not construct the missing global coverage
proofs.

## Basin-prime records

The existing raw basin record is

```text
p      natural-number prime candidate
steps  shortcut-Collatz iteration count
```

Its Boolean checker verifies

```text
Nat.Prime p
and
iterate steps p = target.
```

An effective AHVR/Mazur search may output many candidate records, but the
trusted input only needs one record whose checker evaluates to `true` for each
admissible target.

## Prime-defect rank graph

For a fixed state count `k`, the untrusted finite data are

```text
rank[i]          natural rank of state i
predecessors[i]  finite set of proposed lower states
```

The executable checker evaluates the finite proposition

```text
forall i j,
  j in predecessors[i] -> rank[j] < rank[i].
```

The checker is exhaustive because both state variables range over `Fin k`.
The theorem

```lean
Certificate.RawPrimeDefectGraph.check_sound
```

lifts `check = true` to the corresponding strict-rank proposition.

## Coverage remains explicit

Finite rank data alone cannot prove Collatz. The proof-carrying
`PrimeDefectCoverage` still has to establish:

```text
propagates:
  every unresolved state has an unresolved listed predecessor

captures:
  every prime lacking a strict smaller-prime coalescence witness
  is represented by an unresolved state.
```

After these two statements are supplied, the checked raw graph is converted to
`PrimeDefectMajorant`; natural-rank induction eliminates all defect states.

## External generator boundary

A C or Python generator may propose:

- basin primes and iteration lengths;
- state counts;
- rank arrays;
- predecessor adjacency lists.

These values are untrusted. Lean recomputes primality, orbit equalities, and
all finite rank inequalities. The coverage theorem is not replaced by a flag,
an empirical test, or a numerical density estimate.

## Current evidence

```text
source preparation: prepared
native work: not submitted; no exact worker assigned
final certification: none
database admission: none
published certified binary: none
```

No local Lean/Lake execution or fallback compilation is part of this source
batch.
