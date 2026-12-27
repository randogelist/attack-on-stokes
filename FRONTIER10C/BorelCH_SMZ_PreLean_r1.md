# BorelCH · Strong measure zero · PreLean r1

The target `FRONTIER10C.BorelCH.SMZ.main : FRONTIER10C.BorelCH.T06_Chain`
uses the user's T04–T06 block verbatim in `Spine/Statements.lean`.
This is a candidate proof. The new modules have had static source checks only.

## Declarations

All proof names in this table have prefix `FRONTIER10C.BorelCH.SMZ.`

| Declaration | Conclusion |
|---|---|
| `sierpinski` | `T04_Sierpinski`, namely CH → ¬ BorelConjecture |
| `isometryCounterexample` | `T05_IsometryCounterexample`, namely BorelIsometry → ¬ BorelConjecture |
| `main` | `T06_Chain`, the equivalence and both implications |
| `counterexample_of_ch` | Under CH, one uncountable strong measure zero subset of ℝ of cardinality 𝔠 |
| `counterexample_of_isometry` | The same existence assertion under BorelIsometry |

The theorem `main` has no added input. It applies the frozen
`chain_of_sierpinski` to the proof of T04 supplied here. The existence of the
counterexample still depends on the hypothesis inside each implication.
The construction is in ℝ. It makes no claim that the witness lies in any
particular prescribed Cantor set.

## Proof of T04

1. **Schedule.** Under CH the real sequences have cardinality
   𝔠^ℵ₀ = 𝔠 = ℵ₁. Choose a well-order of the initial ordinal type of that
   cardinal. Write s ≼ t for the resulting order. Each inclusive initial
   segment is countable.
2. **Intervals.** For each positive length sequence ε, center the open
   interval of length ε(2n) at the nth point of a fixed dense sequence.
   Their union U(ε) is open and dense. Use U(ε) = ℝ for requests with a
   nonpositive term so that the family is defined on all real sequences.
3. **Baire.** For every real sequence t, choose x(t) in all U(s) with
   s ≼ t, avoiding every value t(n). This imposes just countably many
   open dense conditions, including the complements of the singletons {t(n)}.
4. **Diagonal.** Set S = range x. If S were countable then some sequence t
   would list all of S, contradicting x(t) ∉ range t. For fixed ε, each x(t)
   outside U(ε) must have t ≼ ε. Hence S ∖ U(ε) lies in the image of a
   countable initial segment and is countable, even if x has repetitions.
5. **Cover.** Given any positive ε, use the intervals from step 2 and
   center the remaining intervals of lengths ε(2n + 1) on an enumeration
   covering S ∖ U(ε). Every length is used exactly as prescribed. The set S
   was fixed before ε was chosen. CH gives its full continuum cardinality.

## Source layout and evidence

- The ZIP is a repository-root overlay for the existing `FRONTIER10C` Lake
  package. It adds only the SMZ modules and this guide.
- Native module target `+FRONTIER10C.BorelCH.SMZ.main:leanArts`.
- Lean `leanprover/lean4:v4.33.0`, Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`.
- The project single-file version `BorelCH_SMZ_PreLean_r1.lean` begins with
  the frozen block, including its import of `FRONTIER10C.BorelCH.main`.
- The standalone version `BorelCH_SMZ_Standalone_r1.lean` includes the ten
  r3 modules inline and uses only `import Mathlib`. Its statement bodies
  are unchanged. Use only one version in any import graph.

The [r3 source](https://github.com/randogelist/attack-on-stokes/tree/cb35723b511e8cc361f04f9ee5b1e02ee42c8054/FRONTIER10C/FRONTIER10C/BorelCH)
and [Leaner 3 work check](https://github.com/randogelist/test/actions/runs/52078572667/job/161029720126)
cover the prerequisite equivalence T01–T03. That result applies only to
the original r3 target. No new native submission or certification is recorded here.
