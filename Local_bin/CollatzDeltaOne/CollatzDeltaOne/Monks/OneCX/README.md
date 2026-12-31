# CollatzMonks OneCX · PreLean r2

The single remaining conjecture is the unchanged `CollatzDeltaOne.Monks.CX_arith`.
The conclusion concerns every positive starting integer for the ordinary map.

```lean
theorem main (ha : CX_arith) : CollatzDensity.OrdinaryCollatz :=
  CollatzDeltaOne.Monks.main positive_density ha
```

## Source layout

This archive adds a directory to [the r1 source revision](https://github.com/randogelist/attack-on-stokes/tree/ad874c734c0b28071c3b7e2fa9b126ee6341a7c1/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Monks).
Paths are relative to the repository root. The nine r1 source files are already
in that revision. This addition leaves those files and the package configuration
unchanged. It does not use the separate top-level CollatzMonks package modules.

| Item | Binding |
|---|---|
| Repository base | randogelist/attack-on-stokes at ad874c734c0b28071c3b7e2fa9b126ee6341a7c1 |
| Package | Local_bin/CollatzDeltaOne |
| Toolchain | leanprover/lean4:v4.33.0 |
| Primary module target | +CollatzDeltaOne.Monks.OneCX.main:leanArts |
| Optional comparison target | +CollatzDeltaOne.Monks.OneCX.Comparison:leanArts |

## Removing the density argument

The [ordinary density endpoint](https://github.com/randogelist/attack-on-stokes/blob/ad874c734c0b28071c3b7e2fa9b126ee6341a7c1/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Trimmed/main.lean)
is a theorem with no hypothesis. Its proof applies `close` to `rate`.
The r1 abbreviation `CX_pos` expands to the very same proposition,
`CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY`. It asserts that the share
of integers from 1 through X that eventually hit 1 converges to a positive
number at most 1. Both use the exclusive count cutoff X+1.

The file Spine/Discharge.lean supplies this theorem directly and derives
`dense_indices` without arithmetic hypotheses. The primary module then uses
the original Monks proof and the elementary converse.

| Theorem in CollatzDeltaOne.Monks.OneCX | Conclusion |
|---|---|
| positive_density | CX_pos |
| dense_indices | DenseIndices |
| progression | CX_arith → every 3i+2 reaches 1 |
| main, ordinary | CX_arith → every positive start reaches 1 |
| shortcut | CX_arith → CollatzAP.Collatz |
| wx01 | CX_arith → GapWitnesses |
| arith_iff_collatz | CX_arith ↔ CollatzDensity.OrdinaryCollatz |
| arith_iff_progression | CX_arith ↔ Progression |

## Arithmetic condition

For N = 16^m and an ordinary deadline T, let S contain each i < N for which
3i+2 reaches 1 by T. For a positive step h, let B(h) count the i in S with
some partner i+qh in S for 1 ≤ q ≤ J. Count each i once. Let E contain the
steps h prime to 3 with Jh ≤ N and J B(h) ≥ N for which h itself has not
reached 1 by R. The original conjecture requires

    ∀ J,k ≥ 1, ∀ m₀, ∃ m ≥ m₀, ∀ T, ∃ R ≥ T, k |E| < 2^m.

The density theorem guarantees sufficiently many progression indices at large
scales. The conjecture controls the exceptional steps. If full Collatz holds,
a common deadline for the finite interval [1,N] makes E empty. This converse
explains why the last arithmetic condition has the full strength of Collatz.

## Optional comparison

Comparison.lean imports [PrimeTransfer.Main](https://github.com/randogelist/attack-on-stokes/blob/ad874c734c0b28071c3b7e2fa9b126ee6341a7c1/Local_bin/CollatzDeltaOne/CollatzDeltaOne/PrimeTransfer/Main.lean)
after the primary module. It records a second proof of positivity from
`PrimeTransfer.density` and relates CX_arith to each of the following.

- `PrimeTransfer.DensityOne` says the ordinary share converges to 1.
- `PrimeTransfer.CofinalCertificates` requires finite certificates at unbounded precision.
- `PrimeTransfer.CofinalPairs 3 2` requires arbitrarily large k with X ≥ k
  and a shortcut deadline T such that fewer than X²/k ordered pairs among
  the first X terms 3i+2 have disjoint trails through time T.

The pair test allows different times on the two shortcut trails. The new
equivalences are logical implications through full Collatz. They give no
quantitative conversion between individual finite witnesses.

## Evidence boundary

The [historical evidence](https://github.com/randogelist/attack-on-stokes/blob/ad874c734c0b28071c3b7e2fa9b126ee6341a7c1/Local_bin/CollatzDeltaOne/PrimeTransferNotes/history/Positive-density-evidence.json)
records native work passes at d83693274cca2e497035bd1acbef6b04b819b48a for
the Trimmed prefix targets. The reported dependencies of Trimmed.main were
propext, Classical.choice and Quot.sound. Some supporting source files changed
after that revision. The [later project notes](https://github.com/randogelist/attack-on-stokes/blob/ad874c734c0b28071c3b7e2fa9b126ee6341a7c1/Local_bin/CollatzDeltaOne/PrimeTransferNotes/README.md)
record the subsequent central bound and prime-transfer checks.

This revision is prepared source only. No new native submission or verification
is claimed. The axiom reports in this archive are directives for a future build.
Inspect both the theorem signatures and the reports, since hypotheses passed
as theorem arguments do not appear in the axiom list.
