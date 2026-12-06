import Frontdoor.VariableTailEdge
import Frontdoor.GeometryContracts
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# FRONTDOOR: explicit finite covers from digit prefixes

The index type records each admissible finite digit word using zero-based
finite coordinates. Extending it by constant-one digits gives a concrete
finite prefix. The tail bound places every coded value in the associated
closed interval of length `coverWidth`.

The number of intervals is exactly `prefixCount`; injectivity of the
coding map or of the finite prefixes is not required for this upper cover.
No research axiom is imported. Static source candidate; native verification
is separate.
-/

noncomputable section

open scoped BigOperators

namespace NumberTheory.Frontdoor

abbrev PrefixDigits (b : ℕ) (s : ℝ) (n : ℕ) :=
  ∀ j : Fin n, Fin (alphabet b s j)

def prefixDigitStream (b : ℕ) (s : ℝ) (n : ℕ)
    (d : PrefixDigits b s n) : ℕ → ℕ :=
  fun j ↦ if hj : j < n then (d ⟨j, hj⟩).val + 1 else 1

def prefixInterval (b : ℕ) (s : ℝ) (n : ℕ)
    (d : PrefixDigits b s n) : Set ℝ :=
  Set.Icc (finitePrefix b (prefixDigitStream b s n d) n)
    (finitePrefix b (prefixDigitStream b s n d) n + coverWidth b s n)

theorem prefixDigits_card (b : ℕ) (s : ℝ) (n : ℕ) :
    Fintype.card (PrefixDigits b s n) = prefixCount b s n := by
  classical
  simp only [PrefixDigits, Fintype.card_pi, Fintype.card_fin,
    prefixCount, Fin.prod_univ_eq_prod_range]

theorem prefixInterval_ediam (b : ℕ) (s : ℝ) (n : ℕ)
    (d : PrefixDigits b s n) :
    Metric.ediam (prefixInterval b s n d) = ENNReal.ofReal (coverWidth b s n) := by
  simp only [prefixInterval, Real.ediam_Icc, add_sub_cancel_left]

theorem H_subset_prefixIntervals
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1) (n : ℕ) :
    H b s ⊆ ⋃ d : PrefixDigits b s n, prefixInterval b s n d := by
  classical
  rintro x ⟨c, hc, rfl⟩
  let d : PrefixDigits b s n := fun j ↦
    ⟨c j - 1, by
      have hlow := (hc j).1
      have hhigh := (hc j).2
      omega⟩
  have hd : ∀ j : ℕ, j < n → prefixDigitStream b s n d j = c j := by
    intro j hj
    simp only [prefixDigitStream, dif_pos hj]
    change c j - 1 + 1 = c j
    exact Nat.sub_add_cancel (hc j).1
  have hp : finitePrefix b (prefixDigitStream b s n d) n = finitePrefix b c n := by
    unfold finitePrefix
    apply congrArg (fun z : ℝ ↦ (seed b : ℝ) / (denom b 0 : ℝ) + z)
    apply Finset.sum_congr rfl
    intro j hj
    rw [hd j (Finset.mem_range.mp hj)]
  have htail := value_sub_finitePrefix_bounds b hb s hs ht c hc n
  change 0 < value b c - finitePrefix b c n ∧
    value b c - finitePrefix b c n ≤ coverWidth b s n at htail
  refine Set.mem_iUnion.2 ⟨d, ?_⟩
  change finitePrefix b (prefixDigitStream b s n d) n ≤ value b c ∧
    value b c ≤ finitePrefix b (prefixDigitStream b s n d) n + coverWidth b s n
  rw [hp]
  constructor
  · linarith only [htail.1]
  · linarith only [htail.2]

end NumberTheory.Frontdoor
