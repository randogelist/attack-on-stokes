# BorelCH · Strong measure zero additive bases · PreLean r2

**Main target** `FRONTIER10C.BorelCH.SMZ.AdditiveBasis.main` retains T09, the equivalence between CH and the existence of a strong measure zero set S of cardinality ℵ₁ with S + S = ℝ. The module also exports T10 through T13. The new conclusions concern a single fixed S, chosen before any deletions or target sums.

**Evidence** Static preparation only. The new source has no native build result, axiom audit or final certification.

## Strongest statement

```lean
theorem ch_iff_full_multiplicity :
    CH ↔ ∃ S : Set ℝ, StrongMeasureZero S ∧ Cardinal.mk ↥S = Cardinal.aleph 1 ∧
      ∀ D : Set ℝ, D.Countable → ∀ r : ℝ,
        Cardinal.mk ↥(sumFiber (S \ D) r) = Cardinal.aleph 1
```

The fiber consists of the real numbers x in the remaining set for which r − x belongs to that same set. Each such x gives precisely one ordered representation r = x + (r − x). Repeated summands are allowed. The final declaration `borelIsometry_iff_full_multiplicity` supplies the equivalent formulation using the project’s Borel isometry principle.

## Endpoints

The proposition names are in `FRONTIER10C.BorelCH` and the proof declarations in `FRONTIER10C.BorelCH.SMZ.AdditiveBasis`.

| ID | Proof declaration | Statement |
|---|---|---|
| T07 | `forward` | CH supplies a strong measure zero additive basis of size ℵ₁. |
| T08 | `converse` | Such a basis implies CH by cardinal arithmetic. |
| T09 | `main` | The original CH equivalence. |
| T10 | `chain` | BorelIsometry ↔ CH ↔ SMZAdditiveBasis, followed by implication to ¬BorelConjecture. |
| T11 | `fiber_criterion` | For every S, surviving every countable deletion is equivalent to uncountability of every sum fiber. No CH or SMZ assumption is needed. |
| T12 | `ch_iff_countable_deletion` | CH is equivalent to the existence of a strong measure zero basis of size ℵ₁ surviving all countable deletions. |
| T13 | `ch_iff_full_multiplicity` | CH is equivalent to the existence of such a set retaining ℵ₁ representations of every real after every countable deletion. |

## Proof outline

1. **Reflection.** For each real sequence t set r = t(0). For each active dense open set U, intersect U with its preimage under x ↦ r − x. Apply the existing countable Baire lemma to choose x(t) outside the range of t in every active intersection. Take y(t) = t(0) − x(t) and S the union of both ranges.
2. **Multiplicity.** Fix r. If its fiber were countable, cover the fiber by the range of a sequence f. Choose the sequence t with t(0) = r and t(n+1) = f(n). Both x(t) and y(t) are in S, so x(t) belongs to that fiber. But x(t) avoids every term of t, including every f(n). This proves uncountability simultaneously for all r.
3. **Strong measure zero.** For each scheduled test, failures lie in the images of one countable initial segment under x and y. The earlier interval construction uses even lengths for the dense open union and odd lengths for the remaining countable set. CH fixes the size of S at ℵ₁.
4. **Deletions.** For fixed r, deleting D removes only first summands in D or r − D. Both sets are countable, so every remaining fiber is still uncountable. Conversely if one fiber is countable, deleting that fiber removes all representations of its target. Under CH the surviving fibers all have cardinality ℵ₁.
5. **Reverse direction.** The pointwise cardinal bound gives 𝔠 ≤ ℵ₁ · ℵ₁ = ℵ₁. The reverse bound ℵ₁ ≤ 𝔠 holds in ZFC. This direction only needs a sum cover by two sets of size at most ℵ₁.

## Package

| Item | Value |
|---|---|
| Layout | Repository-root overlay with seven Lean modules under `FRONTIER10C/FRONTIER10C/BorelCH/SMZ/AdditiveBasis/` |
| Package | `FRONTIER10C` |
| Native target | `+FRONTIER10C.BorelCH.SMZ.AdditiveBasis.main:leanArts` |
| Import | `import FRONTIER10C.BorelCH.SMZ.AdditiveBasis.main` |
| Existing dependency | `FRONTIER10C.BorelCH.SMZ.main` |
| Source snapshot | [attack-on-stokes main](https://github.com/randogelist/attack-on-stokes/tree/f5572849cf4f1ab9c7091df0dd076c8d66e4e0cf/FRONTIER10C) |
| Lean | `leanprover/lean4:v4.33.0` |
| Mathlib | `db584cd6d46c92f209a44c0f1c829460d327499d` |
| Overlay Lean lines | 329 total, +147 from r1 |

Use r2 as a complete replacement for the r1 overlay. The original project SMZ and BorelCH modules stay unchanged. For single-file use, choose either the 335-line project file importing the existing SMZ root or the 1,207-line standalone file importing only Mathlib. Each layout defines the same new names, so use only one per import graph.

The [SMZ dependency work check](https://github.com/randogelist/test/actions/runs/52081477161/job/161039123616) is scoped to the earlier module. The r2 candidate awaits a separate native check.
