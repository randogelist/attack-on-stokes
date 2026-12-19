import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! A finite reverse triangle bound for geometrically separated weights. -/

noncomputable section

namespace Secondgen.Admission.FixedOdd

/-- Every weight is controlled by the norm of the sum. At a maximal weight
the sum of the remaining terms has norm at most five ninths of that weight. -/
theorem dominant_sum {ι : Type} (S : Finset ι) (w : ι → ℝ) (f : ι → ℂ) (r H : ℝ)
    (hr : 1 < r) (hH : 0 ≤ H) (hgap : 9 * H ≤ 5 * (r - 1))
    (hw : ∀ i ∈ S, 0 < w i)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → w i * r ≤ w j ∨ w j * r ≤ w i)
    (hf : ∀ i ∈ S, w i ≤ ‖f i‖ ∧ ‖f i‖ ≤ H * w i)
    (i : ι) (hi : i ∈ S) : (4 / 9 : ℝ) * w i ≤ ‖∑ j ∈ S, f j‖ := by
  classical
  clear hH
  have below (T : Finset ι) (hT : T ⊆ S) (k : ι) (hk : k ∈ T)
      (hm : ∀ j ∈ T, w j ≤ w k) : ∀ j ∈ T.erase k, w j * r ≤ w k := by
    intro j hj
    obtain ⟨hne, hjT⟩ := Finset.mem_erase.mp hj
    rcases hsep j (hT hjT) k (hT hk) hne with h | h
    · exact h
    · have hlt : w k < w k * r := by
        simpa only [mul_one] using mul_lt_mul_of_pos_left hr (hw k (hT hk))
      exact False.elim ((not_le_of_gt hlt) (h.trans (hm j hjT)))
  -- The ceiling M is an external weight, so this also covers the empty tail.
  have tail (T : Finset ι) : T ⊆ S → ∀ M : ℝ, 0 ≤ M →
      (∀ j ∈ T, w j * r ≤ M) → 9 * ‖∑ j ∈ T, f j‖ ≤ 5 * M := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      intro hT M hM hB
      by_cases he : T = ∅
      · rw [he, Finset.sum_empty, norm_zero, mul_zero]
        linarith only [hM]
      obtain ⟨k, hk, hm⟩ := T.exists_max_image w (Finset.nonempty_iff_ne_empty.mpr he)
      have hkS := hT hk
      have hsub : T.erase k ⊆ S := (Finset.erase_subset k T).trans hT
      have hrest := ih (T.erase k) (Finset.erase_ssubset hk) hsub (w k)
        (hw k hkS).le (below T hT k hk hm)
      have hscale := mul_le_mul_of_nonneg_right hgap (hw k hkS).le
      rw [mul_assoc, mul_assoc (5 : ℝ), sub_mul, one_mul, mul_comm r (w k)] at hscale
      have htri := norm_add_le (f k) (∑ j ∈ T.erase k, f j)
      rw [← Finset.add_sum_erase T f hk]
      linarith only [htri, hrest, hscale, (hf k hkS).2, hB k hk]
  obtain ⟨k, hk, hm⟩ := S.exists_max_image w ⟨i, hi⟩
  have htail := tail (S.erase k) (Finset.erase_subset k S) (w k) (hw k hk).le
    (below S (fun _ hx => hx) k hk hm)
  have hlower : ‖f k‖ ≤ ‖f k + ∑ j ∈ S.erase k, f j‖ + ‖∑ j ∈ S.erase k, f j‖ := by
    simpa only [add_sub_cancel_right] using
      norm_sub_le (f k + ∑ j ∈ S.erase k, f j) (∑ j ∈ S.erase k, f j)
  rw [← Finset.add_sum_erase S f hk]
  linarith only [htail, hlower, (hf k hk).1, hm i hi]

end Secondgen.Admission.FixedOdd

end
