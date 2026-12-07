# Constructive first-return track at `20 mod 27`

This is an auxiliary constructive closure track inside `attack-on-collatz`.
It does **not** replace the folder's primary
`AHVRPNT_COLLATZ_TOTAL_VARIATION` target.

## Integrated theorem

The root package now exposes

```lean
AttackOnCollatz.MONKS_AND_FINITE_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ
```

with the effective statement

```text
DivergentOrbitHitsTwentyModTwentySeven
→ NontrivialCycleHitsTwentyModTwentySeven
→ (C : FiniteReturnCertificate27)
→ C.Valid
→ AttackOnCollatz.CollatzConjecture
```

Here

```lean
AttackOnCollatz.CollatzConjecture
```

means that every positive natural number reaches `1` under the root package's
shortcut map `step` and iterator `iterate`.

The integration module proves that the root package's `step` and `iterate` are
identical to the already separated `FrontierSuper.shortcut` and
`FrontierSuper.iter` dynamics.  The closure theorem is therefore imported
without changing its mathematical inputs.

## Source graph

```text
AttackOnCollatz/Definitions.lean
        │
        └── AttackOnCollatz/Constructive27.lean
                │
                └── frontier-super-cofinal/FrontierSuper/Constructive27.lean
                        ├── Capture27.lean
                        └── ReturnCertificate27.lean
                                └── FirstReturn27.lean
```

The root `AttackOnCollatz.lean` entrypoint imports
`AttackOnCollatz.Constructive27`.

## Remaining obligations

### Capture inputs

The literature-facing inputs remain explicit:

```lean
DivergentOrbitHitsTwentyModTwentySeven
NontrivialCycleHitsTwentyModTwentySeven
```

They assert that every unbounded positive shortcut orbit, and every bad
positive periodic orbit, respectively, intersects the class `20 mod 27`.
The project does not silently assert these statements as proved constants.

### Finite return certificate

A certificate consists of finite residue data:

```lean
structure FiniteReturnCertificate27 where
  stateCount : Nat
  stateCount_pos : 0 < stateCount
  stateRank : Fin stateCount → Nat
  edges : List (Fin stateCount × Fin stateCount)
```

The state of `n` is `n % stateCount`.  Its executable checker verifies

```text
rank(target) < rank(source)
```

for every listed edge.  The remaining coverage obligation is

```text
m is the first positive return of n to 20 mod 27
→ (m mod stateCount, n mod stateCount) is a listed edge.
```

A valid certificate therefore yields a well-founded ranking for the complete
first-return relation.

## Native work evidence inherited by the integration

The following exact nested modules have native E-worker work passes:

| Module | Source | Worker | Run / job | Result |
| --- | --- | --- | --- | --- |
| `FrontierSuper.FirstReturn27` | `6281da7dd746230dae857df8ab4d471a402dad9e` | `leaner-e-02` | `47870409827 / 146808238756` | exit `0` |
| `FrontierSuper.Capture27` | `57eb96e260cc8cae841f770ffea6c9173757df86` | `leaner-e-02` | `47872021105 / 146813879873` | success |
| `FrontierSuper.ReturnCertificate27` | `959044406e606047d2056074c55e717342fb9780` | `leaner-e-02` | `47872291320 / 146814842136` | success |

These are native work checks, not final certification, database admission, or
an unconditional Collatz proof.  The new root wrapper and aggregate
`AttackOnCollatz` target require a separately assigned native work check.

## Active constructive target

The active finite-object target is

```text
∃ C : FiniteReturnCertificate27, C.Valid
```

together with formal adapters for the two capture inputs.  No concrete valid
certificate is claimed in this document.
