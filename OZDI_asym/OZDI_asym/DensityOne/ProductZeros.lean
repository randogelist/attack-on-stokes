import OZDI_asym.DensityOne.ExponentialZeros
import Mathlib.Data.Fintype.Card

/-!
# A distinguished term in a sum of powers

In the expansion of a determinant several permutations may give the same
product. Grouping by product keeps all cancellations within each group.
The strictly smallest product has a single term.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

/-- At least as many zero samples as terms force the coefficient of a
strictly smallest positive base to vanish. Other bases may coincide. -/
theorem product_sum_unique {α : Type*} [Fintype α] (T : Finset ℕ)
    (b c : α → ℝ) (p : α) (hb : ∀ j, 0 < b j)
    (hmin : ∀ j, j ≠ p → b p < b j) (hcard : Fintype.card α ≤ T.card)
    (hz : ∀ u ∈ T, (∑ j, c j * (b j) ^ u) = 0) : c p = 0 := by
  classical
  let S := Finset.univ.image b
  let d (x : ℝ) := ∑ j : α, if b j = x then c j else 0
  have hmem (j : α) : b j ∈ S := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have hpos (x : ℝ) (hx : x ∈ S) : 0 < x := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact hb j
  have hinj : Set.InjOn Real.log (↑S : Set ℝ) := by
    intro x hx y hy h
    exact Real.log_injOn_pos (Set.mem_Ioi.mpr (hpos x hx))
      (Set.mem_Ioi.mpr (hpos y hy)) h
  have hdp : d (b p) = c p := by
    unfold d
    rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ p)]
    · exact if_pos rfl
    · intro j _ hj
      exact if_neg (ne_of_gt (hmin j hj))
  rw [← hdp]
  refine exp_sum_unique S Real.log d hinj (T.image fun u : ℕ => (u : ℝ)) ?_ ?_ (b p) (hmem p)
  · rw [Finset.card_image_of_injective T
      (Nat.cast_injective : Function.Injective (fun n : ℕ => (n : ℝ)))]
    have hs : S.card ≤ (Finset.univ : Finset α).card := Finset.card_image_le
    rw [Finset.card_univ] at hs
    exact hs.trans hcard
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    unfold d
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr rfl ?_) (hz u hu)
    intro j _
    rw [Finset.sum_eq_single_of_mem (b j) (hmem j)]
    · rw [if_pos rfl, Real.exp_nat_mul, Real.exp_log (hb j)]
    · intro y _ hne
      rw [if_neg (Ne.symm hne), zero_mul]

end Secondgen.Admission.OZDIAsym.DensityOne

end
