# MO-152672 · Smooth approximation in local Sobolev spaces

[Problem](https://lefttosolve.com/p/mo-152672) · [Statement](Mo152672/Main.lean) · [Native proof](Mo152672/NativeSolution/Spine/Sobolev.lean) · [Endpoint](Mo152672/NativeSolution/main.lean)

For an open subset Ω of Euclidean space and 1 ≤ p < ∞, a single sequence of globally smooth functions approximates the given function and all its weak derivatives through order k in Lᵖ on every compact subset of Ω.

## Lean entry points

The package uses Lean 4.33.0 and the local [NativeMathlib433](../LeanCutout/NativeMathlib/Mathlib433) dependency. The [Lake configuration](lakefile.toml) includes both libraries by default.

| Module | Declaration | Role |
|---|---|---|
| [Mo152672.Main](Mo152672/Main.lean) | `OMA.S_mo_152672.mainStatement` | Original proposition and ordered derivative definitions |
| [Mo152672.NativeSolution.Spine.Sobolev](Mo152672/NativeSolution/Spine/Sobolev.lean) | `Mo152672.NativeSolution.smooth_approximation` | Standalone proof importing only Mathlib |
| [Mo152672.NativeSolution.main](Mo152672/NativeSolution/main.lean) | `OMA.S_mo_152672.main` | Checks four definitions by reflexivity and applies the standalone theorem to the exact endpoint |

The declaration target remains `+Mo152672.Main:leanArts`. The proof target is `+Mo152672.NativeSolution.main:leanArts`.

## Earlier proof routes

The [earlier proof spine](SPINE.md) records work at the revisions it cites.
Its aggregate target `Mo152672` and the direct and replay targets are optional.
Use `Mo152672NativeSolution` and `Mo152672DirectClosure` separately because
both declare `OMA.S_mo_152672.main`. The standalone `Mo152672SubmissionReplay`
declares `OMA.solution` and repeats definitions from the earlier spine.
The two default targets above are unchanged.

## Proof guide

For each compact V inside Ω, enlarge V to a compact buffer K inside Ω. Convolve the indicator restriction of the function to K with a shrinking smooth kernel. Once the translated reflected kernel is supported inside K, the weak derivative identity applies directly. Its sign cancels the reflection sign in the ordered derivative. This step avoids differentiating the indicator across the boundary of K.

The probability average estimate and translation continuity give strong Lᵖ convergence. A finite common scale covers all derivatives through order k. A compact exhaustion then supplies one sequence for all V.

## Evidence and attribution

The [native source revision](https://github.com/randogelist/attack-on-stokes/tree/e39ab91204d5f2073d9ee1777674fcfe8d6cf8e4/mo152672/Mo152672/NativeSolution) has a recorded Leaner-05 work check for the proof target with exit 0, run 51897582877. That record applies to the source revision. The integration on main has a different Lake configuration and has not been separately compiled or certified.

The [upstream statement](https://github.com/lefttosolve2/open-math-agents/blob/b3a7abf56dc82c3ba0c7f2b664eb97812bfc1731/statements/mo-152672.lean) supplies the definitions. The standalone proof identifies its earlier local source and retains the statement attribution in [LICENSE-OMA](Mo152672/NativeSolution/LICENSE-OMA) and [NOTICE-OMA](Mo152672/NativeSolution/NOTICE-OMA).
