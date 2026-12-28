import Mathlib

set_option autoImplicit false

noncomputable section

namespace R07GL2.Scaled.R12.Moments

open scoped Classical

variable {α ι : Type*}

/-- Product of the magnitudes indexed by the chosen powers. -/
def prodVal (J : Finset ι) (P : α → ι → ℝ) (a : α) : ℝ :=
  ∏ j ∈ J, P a j

/-- Generators in the frequency cap passing the order and magnitude tests. -/
def selected (cap : Finset α) (J : Finset ι) (P : α → ι → ℝ)
    (t : ℝ) (keep : α → Prop) [DecidablePred keep] : Finset α := by
  classical
  exact cap.filter (fun a => keep a ∧ ∀ j ∈ J, t ≤ P a j)

@[simp] theorem selected_spec {cap : Finset α} {J : Finset ι} {P : α → ι → ℝ}
    {t : ℝ} {keep : α → Prop} [DecidablePred keep] {a : α} :
    a ∈ selected cap J P t keep ↔ a ∈ cap ∧ keep a ∧ ∀ j ∈ J, t ≤ P a j := by
  classical
  simp only [selected, Finset.mem_filter]

private theorem sum_square (s : Finset α) (f : α → ℝ) :
    (∑ a ∈ s, f a) ^ 2 ≤ (s.card : ℝ) * ∑ a ∈ s, f a ^ 2 := by
  simpa using (Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f)

variable [DecidableEq ι]

/-- The loss from one small factor is bounded by the second moment
of the product with that factor removed. -/
theorem retained_second (cap : Finset α) (J : Finset ι) (w : α → ℝ)
    (P : α → ι → ℝ) (t A : ℝ) (B : ι → ℝ)
    (hw : ∀ a ∈ cap, 0 ≤ w a)
    (hp : ∀ a ∈ cap, ∀ j ∈ J, 0 ≤ P a j)
    (h2 : A ≤ ∑ a ∈ cap, w a * prodVal J P a ^ 2)
    (hmiss : ∀ j ∈ J, (∑ a ∈ cap, w a * prodVal (J.erase j) P a ^ 2) ≤ B j) :
    A - t ^ 2 * (∑ j ∈ J, B j) ≤
      ∑ a ∈ cap.filter (fun a => ∀ j ∈ J, t ≤ P a j), w a * prodVal J P a ^ 2 := by
  classical
  let badCost (a : α) (j : ι) := w a * prodVal (J.erase j) P a ^ 2
  have pointwise (a : α) (ha : a ∈ cap) :
      w a * prodVal J P a ^ 2 ≤
        (if ∀ j ∈ J, t ≤ P a j then w a * prodVal J P a ^ 2 else 0) +
          t ^ 2 * (∑ j ∈ J, badCost a j) := by
    have hn (j : ι) (_ : j ∈ J) : 0 ≤ badCost a j :=
      mul_nonneg (hw a ha) (sq_nonneg _)
    by_cases h : ∀ j ∈ J, t ≤ P a j
    · rw [if_pos h]
      exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg t) (Finset.sum_nonneg hn))
    · rw [if_neg h, zero_add]
      push_neg at h
      obtain ⟨j, hj, hjt⟩ := h
      have hprod : prodVal J P a = P a j * prodVal (J.erase j) P a :=
        (Finset.mul_prod_erase J (fun i => P a i) hj).symm
      have hs : P a j ^ 2 ≤ t ^ 2 := by
        simpa only [sq] using mul_self_le_mul_self (hp a ha j hj) hjt.le
      calc
        w a * prodVal J P a ^ 2 = P a j ^ 2 * badCost a j := by
          rw [hprod]
          dsimp only [badCost]
          ring
        _ ≤ t ^ 2 * badCost a j := mul_le_mul_of_nonneg_right hs (hn j hj)
        _ ≤ t ^ 2 * (∑ i ∈ J, badCost a i) :=
          mul_le_mul_of_nonneg_left (Finset.single_le_sum hn hj) (sq_nonneg t)
  apply sub_le_iff_le_add.mpr
  rw [Finset.sum_filter]
  calc
    A ≤ ∑ a ∈ cap, ((if ∀ j ∈ J, t ≤ P a j then w a * prodVal J P a ^ 2 else 0)
        + t ^ 2 * (∑ j ∈ J, badCost a j)) := h2.trans (Finset.sum_le_sum pointwise)
    _ = (∑ a ∈ cap, if ∀ j ∈ J, t ≤ P a j then w a * prodVal J P a ^ 2 else 0)
        + t ^ 2 * (∑ j ∈ J, ∑ a ∈ cap, badCost a j) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    _ ≤ _ := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hmiss) (sq_nonneg t))

/-- Finite form of the second and fourth moment argument in §86.
The budget charges every generator failing the order test, including
any that also fail a magnitude test. Taking keep identically true
gives the count before deleting the low orders. -/
theorem lower_count (cap : Finset α) (J : Finset ι) (w : α → ℝ)
    (P : α → ι → ℝ) (t : ℝ) (keep : α → Prop) [DecidablePred keep]
    (A F W : ℝ) (B : ι → ℝ) (goal : ℝ)
    (hw : ∀ a ∈ cap, 0 ≤ w a) (hw' : ∀ a ∈ cap, w a ≤ W)
    (hp : ∀ a ∈ cap, ∀ j ∈ J, 0 ≤ P a j)
    (h2 : A ≤ ∑ a ∈ cap, w a * prodVal J P a ^ 2)
    (h4 : (∑ a ∈ cap, w a * prodVal J P a ^ 4) ≤ F)
    (hmiss : ∀ j ∈ J, (∑ a ∈ cap, w a * prodVal (J.erase j) P a ^ 2) ≤ B j)
    (hgap : 0 ≤ A - t ^ 2 * (∑ j ∈ J, B j))
    (hpos : 0 < W * F)
    (hbudget : (goal + ((cap.filter fun a => ¬keep a).card : ℝ)) * (W * F)
      ≤ (A - t ^ 2 * (∑ j ∈ J, B j)) ^ 2) :
    goal ≤ ((selected cap J P t keep).card : ℝ) := by
  classical
  let G := cap.filter (fun a => ∀ j ∈ J, t ≤ P a j)
  let f (a : α) := w a * prodVal J P a ^ 2
  have hsub : G ⊆ cap := Finset.filter_subset _ _
  have hnonneg (a : α) (ha : a ∈ cap) : 0 ≤ w a * prodVal J P a ^ 4 :=
    mul_nonneg (hw a ha) (by positivity)
  have hF : 0 ≤ F := (Finset.sum_nonneg hnonneg).trans h4
  have hW : 0 ≤ W := by
    by_contra hn
    have hle : W ≤ 0 := (lt_of_not_ge hn).le
    exact (not_le_of_gt hpos) (mul_nonpos_of_nonpos_of_nonneg hle hF)
  have hf : (∑ a ∈ G, f a ^ 2) ≤ W * F := by
    calc
      (∑ a ∈ G, f a ^ 2) ≤ ∑ a ∈ G, W * (w a * prodVal J P a ^ 4) := by
        apply Finset.sum_le_sum
        intro a ha
        calc
          f a ^ 2 = w a * (w a * prodVal J P a ^ 4) := by
            dsimp only [f]
            ring
          _ ≤ W * (w a * prodVal J P a ^ 4) :=
            mul_le_mul_of_nonneg_right (hw' a (hsub ha)) (hnonneg a (hsub ha))
      _ = W * ∑ a ∈ G, w a * prodVal J P a ^ 4 := by rw [Finset.mul_sum]
      _ ≤ W * F := mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun a ha _ => hnonneg a ha)).trans h4) hW
  have hmass : A - t ^ 2 * (∑ j ∈ J, B j) ≤ ∑ a ∈ G, f a :=
    retained_second cap J w P t A B hw hp h2 hmiss
  have hcount : goal + ((cap.filter fun a => ¬keep a).card : ℝ) ≤ (G.card : ℝ) := by
    refine le_of_mul_le_mul_right ?_ hpos
    calc
      (goal + ((cap.filter fun a => ¬keep a).card : ℝ)) * (W * F)
          ≤ (A - t ^ 2 * (∑ j ∈ J, B j)) ^ 2 := hbudget
      _ ≤ (∑ a ∈ G, f a) ^ 2 := by
        simpa only [sq] using mul_self_le_mul_self hgap hmass
      _ ≤ (G.card : ℝ) * (∑ a ∈ G, f a ^ 2) := sum_square G f
      _ ≤ (G.card : ℝ) * (W * F) :=
        mul_le_mul_of_nonneg_left hf (by positivity)
  have hcover : G ⊆ selected cap J P t keep ∪ cap.filter (fun a => ¬keep a) := by
    intro a ha
    have ha' := Finset.mem_filter.mp ha
    by_cases hk : keep a
    · exact Finset.mem_union.mpr (Or.inl (selected_spec.mpr ⟨ha'.1, hk, ha'.2⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨ha'.1, hk⟩))
  have hcard : G.card ≤ (selected cap J P t keep).card +
      (cap.filter fun a => ¬keep a).card :=
    (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hcardR : (G.card : ℝ) ≤ ((selected cap J P t keep).card : ℝ) +
      ((cap.filter fun a => ¬keep a).card : ℝ) := by
    exact_mod_cast hcard
  exact le_of_add_le_add_right (hcount.trans hcardR)

end R07GL2.Scaled.R12.Moments

end
