# QQRH Parts A and B

## Unified native target

`+QQRH_PartA.Combined:leanArts`

One Lean 4.33.0 job checks both original mains. The theorem
`QQRHPrimeRootArithmetic.PartA.unified` pairs the generic Part A implication
with the frozen Part B witness, cofinal slopes and the RH conclusion.
The same module emits seven type checks and 24 distinct axiom reports.
This keeps the report complete when compatible imports come from the cache.
Match the job to its exact source revision and check the terminal build
and the reports together.

The independent §09 estimates in `Arithmetic` are outside this run.

## Part A alone

`+QQRH_PartA.main:leanArts`

```lean
theorem partA (K : ℕ → ℕ) :
    CX_this K → (RHMaster.CofinalSlopeQQRH → _root_.RiemannHypothesis) :=
  fun _ => rh_of_cofinal
```

All new theorems use the namespace `QQRHPrimeRootArithmetic.PartA`.
The theorem `partA_score` specializes this statement to the published §04
score. The main target imports the score definition and keeps the completed
Part B proof outside its import graph. The original `CX_this` is imported
unchanged.

The project defines cofinality over the positive real slopes. For each
M > 0 there must be m ≥ M for which the open wedge
|Im z| < m |Re z − 1/2| contains no zeta zero in 0 < Re z < 1.
The second premise therefore suffices by
`RHMaster.rh_iff_cofinalSlopeQQRH.mpr`. The first premise is redundant for
this implication.

The converse direction inside the frozen equivalence also matters.
`rh_of_CX_this` applies the factor-to-RH direction to the supplied
factor-16 witness. `cofinal_of_CX_this` then obtains cofinality through RH.
This proves a separate logical consequence. It gives no independent
arithmetic explanation of cofinality.

## Additional targets

| Target | Scope |
| --- | --- |
| `+QQRH_PartA.Combined:leanArts` | `after_partB` applies Part A to the published Part B theorem. `partAB` supplies the cofinal premise from the existing project cap. |
| `+QQRH_PartA.Arithmetic:leanArts` | `cofinal_of_score_estimates` uses only the factor projection of the frozen endpoint, with the §07 and §09 analytic estimates as explicit hypotheses. |

The combined proof works directly with the cap on powers of X. A right-hand
zero would violate the cap at X = exp(4 + 2/(Re z − 1/2)). Reflection of
the completed xi rules out a left-hand zero. This supplies every positive
slope before invoking the cofinal criterion. The cap already suffices for
RH, and the argument for the slopes is independent of Part B.

For the arithmetic target, one coefficient B ≥ 0 must satisfy both bounds.

* `QuarticBounds K B` requires Bm⁴ − Cm² ≤ K(m) ≤ Bm⁴ for all sufficiently large m.
* `ZeroControl B` requires δ² ≤ B(γ² − δ²) for every strip zero with δ = Re z − 1/2 and γ = Im z.

On any sufficiently late good edge p → q, the prime chain gives q ≥ 2p + 1.
Then q⁴ − 16p⁴ ≥ q³ and Bq³ ≤ Cq². A good edge with q > C/B rules out
B > 0. For B = 0 the slope inequality holds for every positive M, and
the witness m = M suffices. The file proves this reduction conditionally.
It leaves the joint analytic estimates for the actual score as hypotheses.
These hypotheses are absent from both the main and combined targets.

## Project layout and verification

The archive contains a sibling directory `qqrh-part-a` for the
[inspected repository revision](https://github.com/randogelist/attack-on-stokes/tree/acf6c1b46b0f3d960648145b247bb4352184d038).
It relies on the existing `qqrh-part-b`, `attack-on-primes`, `rh-red` and
`LeanCutout` directories. The Part B tree matches its
[native work-pass revision](https://github.com/randogelist/attack-on-stokes/tree/30af0adce98a85a9f8a26dd625412d4875990470/qqrh-part-b).
The [project cofinality theorem](https://github.com/randogelist/attack-on-stokes/blob/acf6c1b46b0f3d960648145b247bb4352184d038/LeanCutout/CompilePackets/RemoteQQRH/sources/RHMaster/QQRHClosure.lean)
is imported under its original name.

The dependency manifest reuses the nine locked path dependencies of
Part B. The Lake file adds the 15 missing angular and closure modules
and three growth modules. The other 60 modules in the closure's import
graph are already supplied by Part B and HVRResolvent.

`CheckPrelean.cjs` checks source structure, separation of the three targets,
finite algebraic examples and the unified report list against both mains.
It reads the sibling Part B source. Native evidence comes from the assigned
worker for the submitted commit.
