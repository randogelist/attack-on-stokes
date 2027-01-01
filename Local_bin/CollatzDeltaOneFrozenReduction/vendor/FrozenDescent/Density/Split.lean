/- Adapted from Level.Descent.Density.Split by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Support
public import FrozenDescent.Density.Change

/-! Pull back one step. Only the odd branch changes the remaining count. -/

@[expose] public section
namespace CollatzLocal.Descent
open Finset CollatzPosDens.Level.FixedTime CollatzLocal.Rival CollatzLocal.Slide

noncomputable def cell (F : ℕ → Prop) (t k x : ℕ) : ℝ :=
  rho k x * flow F t k x

noncomputable def oddCell (F : ℕ → Prop) (t k : ℕ) : ℝ :=
  ∑ x ∈ (range (span t)).filter Odd, cell F t k x

noncomputable def evenCell (F : ℕ → Prop) (t k : ℕ) : ℝ :=
  ∑ x ∈ (range (span t)).filter (fun x => ¬Odd x), cell F t k x

noncomputable def remaining (F : ℕ → Prop) (t : ℕ) : ℝ :=
  ∑ k ∈ range 116999, ∑ x ∈ range (span t), cell F t (k + 1) x

private theorem odd_cut {A n : ℕ} (hA : n = 3 * A) (y : ℕ) (hy : Odd y) :
    0 ≤ tmap y ∧ tmap y < n ↔ 0 ≤ y ∧ y < 2 * A := by
  have he := (step_back hy).2.2
  omega

theorem pull_step (F : ℕ → Prop) (t k : ℕ) :
    (∑ x ∈ range (span t), cell F t (k + 1) x) =
      evenCell F (t + 1) (k + 1) + oddCell F (t + 1) k := by
  obtain ⟨a,ha⟩ := span_triple t
  have e := step_interval k 0 (span t) 0 (2 * a) (flow F t (k + 1)) (odd_cut ha)
  simp only [Nat.mul_zero, Nat.Ico_zero_eq_range] at e
  unfold cell
  refine e.trans (congrArg₂ (· + ·) ?_ ?_)
  · rw [evenCell, span_step]
    refine sum_congr rfl fun y hy => ?_
    have hl : y % 2 = 0 := by
      have hp := (mem_filter.mp hy).2
      rw [Nat.odd_iff] at hp
      omega
    rw [cell, flow_step, hl, pow_zero, Nat.add_zero]
  · unfold oddCell
    rw [span_step]
    have sub : (range (2 * a)).filter Odd ⊆ (range (2 * span t)).filter Odd :=
      filter_subset_filter Odd (range_mono (by omega))
    apply Eq.trans _ (sum_subset sub ?_)
    · refine sum_congr rfl fun y hy => ?_
      have hm := Nat.odd_iff.mp (mem_filter.mp hy).2
      rw [cell, flow_step, hm, pow_one]
    · intro y hy hn
      have ho := (mem_filter.mp hy).2
      have h0 : ¬y < 2 * a := fun h => hn (mem_filter.mpr ⟨mem_range.mpr h,ho⟩)
      have hf : span t ≤ tmap y := by have := (step_back ho).2.2; omega
      rw [cell, flow_step, outside hf, mul_zero, mul_zero]

end CollatzLocal.Descent
end
