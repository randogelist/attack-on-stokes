# Constructive first-return track at `20 mod 27`

This is an auxiliary constructive closure track inside `attack-on-collatz`.
It does **not** replace the folder's primary
`AHVRPNT_COLLATZ_TOTAL_VARIATION` target and does not assert an unconditional
Collatz proof.

## Stable integrated theorem

The stable root endpoint is

```lean
AttackOnCollatz.MONKS_AND_WELLFOUNDED_FIRST_RETURN_27_IMPLIES_COLLATZ
```

with effective statement

```text
DivergentOrbitHitsTwentyModTwentySeven
→ NontrivialCycleHitsTwentyModTwentySeven
→ WellFounded FrontierSuper.FirstReturn27
→ AttackOnCollatz.CollatzConjecture
```

`AttackOnCollatz.CollatzConjecture` means that every positive natural reaches
`1` under the root package's shortcut map `step` and iterator `iterate`.
The wrapper proves that these dynamics agree with `FrontierSuper.shortcut` and
`FrontierSuper.iter`; no second Collatz map is introduced.

## Termination providers

The abstract first-return theorem is intentionally independent of the form of
the termination certificate. The project currently exposes the following
providers.

### Arbitrary well-founded measure

```text
WellFounded r
→ ReturnMeasure27 r measure
→ WellFounded FirstReturn27
```

This permits ordinal, lexicographic, matrix-derived, or valuation-based target
relations without converting them to one natural scalar.

### Lexicographic phase and depth

```text
NatLexReturnMeasure27 phase depth
```

uses the lexicographic order on `(phase n, depth n)`. A return may decrease the
coarse phase regardless of the depth; if the phase is unchanged, the depth
must decrease. This is the intended receiver for a finite residue phase and a
valuation budget.

### Finite certificate interfaces

The residue-only baseline uses a finite rank table and edge list. It is useful
for bounded-return subgraphs, but globally it is stronger than necessary.

The affine certificate adds a state-dependent potential

```text
slope[state(n)] * n + offset[state(n)]
```

and exact affine return rules. The Boolean checker verifies the coefficient
and lower-bound inequalities; coverage of all actual first returns remains an
explicit theorem obligation.

The finite lexicographic certificate source tags each listed edge as either a
phase drop or an equal-phase depth drop. Its native result is tracked
separately until terminal evidence is recorded.

## Arithmetic generators

Two reusable arithmetic sources now have native work passes.

### Dyadic affine generator

For every depth `k` and input `n`, the project computes canonical natural
coefficients satisfying

```text
2^k * iterate k n
  = 3^(oddCount k (n mod 2^k)) * n + prefixShift k (n mod 2^k).
```

Consequently every actual first return carries an exact machine-computable
affine rule derived from its dyadic prefix.

### Odd-run valuation budget

If the first `k` shortcut inputs are all odd, then

```text
2^k * (iterate k n + 1) = 3^k * (n + 1),
2^k ∣ n + 1,
k ≤ padicValNat 2 (n + 1).
```

Thus an all-odd loop has a finite exact two-adic budget. This is the first
proved depth component for the lexicographic certificate search.

## Source graph

```text
AttackOnCollatz/Definitions.lean
├── AttackOnCollatz/Constructive27.lean
│   └── frontier-super-cofinal/FrontierSuper/Constructive27.lean
│       ├── Capture27.lean
│       ├── FirstReturn27.lean
│       ├── ReturnMeasure27.lean
│       ├── LexReturnMeasure27.lean
│       ├── ReturnCertificate27.lean
│       ├── AffineReturnCertificate27.lean
│       └── LexReturnCertificate27.lean
├── AttackOnCollatz/DyadicAffine27.lean
└── AttackOnCollatz/OddRunValuation.lean
```

The aggregate `AttackOnCollatz.lean` imports the constructive wrapper and the
two passed arithmetic-generator modules.

## Remaining obligations

The literature-facing capture statements remain explicit:

```lean
DivergentOrbitHitsTwentyModTwentySeven
NontrivialCycleHitsTwentyModTwentySeven
```

The central new mathematical obligation is one complete termination proof for
the first-return relation. The active finite target is a phase/depth
certificate whose intended depth is

```text
fun n => padicValNat 2 (n + 1)
```

or a refinement of it. One must still prove that every actual first return is
covered and either lowers the finite phase or, at equal phase, lowers the depth.
No such complete certificate is claimed here.

## Native work evidence

All rows below are ordinary native E-worker work checks, not final
certification, database admission, or proof publication.

| Module | Source | Worker | Run / job | Result |
| --- | --- | --- | --- | --- |
| `FrontierSuper.FirstReturn27` | `6281da7dd746230dae857df8ab4d471a402dad9e` | `leaner-e-02` | `47870409827 / 146808238756` | exit `0` |
| `FrontierSuper.Capture27` | `57eb96e260cc8cae841f770ffea6c9173757df86` | `leaner-e-02` | `47872021105 / 146813879873` | success |
| `FrontierSuper.ReturnCertificate27` | `959044406e606047d2056074c55e717342fb9780` | `leaner-e-02` | `47872291320 / 146814842136` | success |
| `FrontierSuper.AffineReturnCertificate27` | `cab9d904e95987e49cee9fcbe030d4cebe92210e` | `leaner-e-02` | `47876962171 / 146830561495` | success |
| `FrontierSuper.FirstReturn27` well-founded extension | `86a775f9436d448bcc75a113c548ecbd56fc2a0f` | `leaner-e-02` | `47878536013 / 146836801475` | success |
| `FrontierSuper.ReturnMeasure27` | `541cfd00750497ac27842935e6eebff3ea986818` | `leaner-e-02` | `47879122154 / 146838901673` | success |
| `FrontierSuper.LexReturnMeasure27` | `313888d4353faac6232d1fbfe397ed5ad2a0ca6a` | `leaner-e-02` | `47879257118 / 146839371437` | success |
| `AttackOnCollatz.DyadicAffine27` | `32b812c58a953c676cb36493b084755624990183` | `leaner-e-02` | `47879471378 / 146840191953` | success |
| `AttackOnCollatz.OddRunValuation` | `7808971ad04e640ad0ccdc74e893c8a2c9925888` | `leaner-e-02` | `47879856425 / 146841481017` | success |
| `AttackOnCollatz.Constructive27` affine root wrapper | `cab9d904e95987e49cee9fcbe030d4cebe92210e` | `leaner-e-02` | `47877260066 / 146832315654` | exit `0` |

Later integrated root, finite-lex, and aggregate requests are not promoted in
this document until their exact terminal results are read.
