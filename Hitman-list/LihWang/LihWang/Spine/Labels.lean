import LihWang.Spine.Counting
import LihWang.Spine.Patterns
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Outside the set of representatives all labels are fixed to a default.
Centering changes the sum over a singleton's available labels to the
negative sum over its forbidden labels. Each such label merges two blocks. -/

noncomputable section
namespace LihWang
open Finset Function

variable {ι α : Type} [Fintype ι] [DecidableEq ι]

def box (d : α) (I : Finset α) (S : Finset ι) : Finset (ι → α) :=
  Fintype.piFinset (fun i : ι => if i ∈ S then I else {d})

def labels (d : α) (I : Finset α) (S : Finset ι) : Finset (ι → α) := by
  classical
  exact (box d I S).filter fun x => Set.InjOn x (↑S : Set ι)

theorem labels_subset_box (d : α) (I : Finset α) (S : Finset ι) :
    labels d I S ⊆ box d I S := by
  classical
  unfold labels
  exact filter_subset _ _

theorem mem_labels {d : α} {I : Finset α} {S : Finset ι} {x : ι → α} :
    x ∈ labels d I S ↔
      (∀ j ∈ S, x j ∈ I) ∧ (∀ j, j ∉ S → x j = d) ∧ Set.InjOn x (↑S : Set ι) := by
  classical
  unfold labels box
  rw [mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨h, hi⟩
    exact ⟨fun j hj => by simpa only [if_pos hj] using h j,
      fun j hj => by simpa only [if_neg hj, mem_singleton] using h j, hi⟩
  · rintro ⟨h, h', hi⟩
    refine ⟨fun j => ?_, hi⟩
    by_cases hj : j ∈ S
    · rw [if_pos hj]
      exact h j hj
    · rw [if_neg hj, mem_singleton]
      exact h' j hj

variable [DecidableEq α] {d : α} {I : Finset α} {S T : Finset ι} {i : ι}

private theorem remove_label (hi : i ∈ S) {x : ι → α} (hx : x ∈ labels d I S) :
    update x i d ∈ labels d I (S.erase i) ∧
      x i ∈ I \ (S.erase i).image (update x i d) := by
  obtain ⟨h, h', inj⟩ := mem_labels.mp hx
  refine ⟨mem_labels.mpr ⟨?_, ?_, ?_⟩, mem_sdiff.mpr ⟨h i hi, ?_⟩⟩
  · intro j hj
    obtain ⟨hne, hj⟩ := mem_erase.mp hj
    rw [update_of_ne hne]
    exact h j hj
  · intro j hj
    by_cases hji : j = i
    · subst j
      simp
    · rw [update_of_ne hji]
      exact h' j (fun hj' => hj (mem_erase.mpr ⟨hji, hj'⟩))
  · intro a ha b hb hab
    obtain ⟨hai, ha⟩ := mem_erase.mp ha
    obtain ⟨hbi, hb⟩ := mem_erase.mp hb
    rw [update_of_ne hai, update_of_ne hbi] at hab
    exact inj ha hb hab
  · intro he
    obtain ⟨a, ha, he⟩ := mem_image.mp he
    obtain ⟨hai, ha⟩ := mem_erase.mp ha
    rw [update_of_ne hai] at he
    exact hai (inj ha hi he)

private theorem add_label {x : ι → α} (hx : x ∈ labels d I (S.erase i))
    {a : α} (ha : a ∈ I \ (S.erase i).image x) (hi : i ∈ S) :
    update x i a ∈ labels d I S := by
  obtain ⟨h, h', inj⟩ := mem_labels.mp hx
  obtain ⟨haI, hf⟩ := mem_sdiff.mp ha
  refine mem_labels.mpr ⟨?_, ?_, ?_⟩
  · intro j hj
    by_cases hji : j = i
    · subst j
      rw [update_self]
      exact haI
    rw [update_of_ne hji]
    exact h j (mem_erase.mpr ⟨hji, hj⟩)
  · intro j hj
    have hji : j ≠ i := fun e => hj (e.symm ▸ hi)
    rw [update_of_ne hji]
    exact h' j (fun e => hj (mem_of_mem_erase e))
  · intro j hj l hl he
    by_cases hji : j = i
    · subst j
      by_cases hli : l = i
      · exact hli.symm
      rw [update_self, update_of_ne hli] at he
      exact (hf (mem_image.mpr ⟨l, mem_erase.mpr ⟨hli, hl⟩, he.symm⟩)).elim
    by_cases hli : l = i
    · subst l
      rw [update_of_ne hji, update_self] at he
      exact (hf (mem_image.mpr ⟨j, mem_erase.mpr ⟨hji, hj⟩, he⟩)).elim
    rw [update_of_ne hji, update_of_ne hli] at he
    exact inj (mem_erase.mpr ⟨hji, hj⟩) (mem_erase.mpr ⟨hli, hl⟩) he

private theorem sum_remove_label (d : α) (I : Finset α) (H : (ι → α) → ℝ)
    (hi : i ∈ S) :
    (∑ x ∈ labels d I S, H x) = ∑ x ∈ labels d I (S.erase i),
      ∑ a ∈ I \ (S.erase i).image x, H (update x i a) := by
  rw [sum_sigma' (σ := fun _ : (ι → α) => α)]
  refine sum_bij (fun x _ => (⟨update x i d, x i⟩ : Σ _ : (ι → α), α)) ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_sigma.mpr (remove_label hi hx)
  · intro x _ y _ he
    have h₁ : update x i d = update y i d := congrArg Sigma.fst he
    have h₂ : x i = y i :=
      congrArg (fun e : Σ _ : (ι → α), α => e.2) he
    funext j
    by_cases hj : j = i
    · subst j
      exact h₂
    simpa only [update_of_ne hj] using congrFun h₁ j
  · rintro ⟨x, a⟩ he
    obtain ⟨hx, ha⟩ := mem_sigma.mp he
    have hx' : x i = d := (mem_labels.mp hx).2.1 i (by simp)
    refine ⟨update x i a, add_label hx ha hi, ?_⟩
    have hrestore : update (update x i a) i d = x := by
      funext j
      by_cases hj : j = i
      · subst j
        rw [update_self, hx']
      rw [update_of_ne hj, update_of_ne hj]
    simp only [hrestore, update_self]
  · intro x _
    change H x = H (update (update x i d) i (x i))
    apply congrArg H
    funext j
    by_cases hj : j = i
    · subst j
      rw [update_self]
    rw [update_of_ne hj, update_of_ne hj]

def labelSum (d : α) (I : Finset α) (F : (ι → α) → ℝ)
    (S : Finset ι) (p : ι → ι) : ℝ :=
  ∑ x ∈ labels d I S, F (x ∘ p)

theorem labelSum_step (d : α) (I : Finset α) (F : (ι → α) → ℝ)
    (hF : ∀ (i : ι) (x : ι → α), ∑ a ∈ I, F (update x i a) = 0)
    (S T : Finset ι) (p : ι → ι) (h : Pattern S T p) (i : ι) (hi : i ∈ T) :
    labelSum d I F S p =
      -∑ j ∈ S.erase i, labelSum d I F (S.erase i) (update p i j) := by
  have he (x : ι → α) (a : α) : update x i a ∘ p = update (x ∘ p) i a := by
    funext j
    by_cases hj : j = i
    · subst j
      simp only [comp_apply, h.fix i (h.sub hi), update_self]
    have hn : p j ≠ i := fun e => hj (h.single i hi j e)
    simp only [comp_apply, update_of_ne hn, update_of_ne hj]
  have hj (x : ι → α) (j : ι) : x ∘ update p i j = update (x ∘ p) i (x j) := by
    funext b
    by_cases hb : b = i
    · subst b
      simp
    simp only [comp_apply, update_of_ne hb]
  unfold labelSum
  rw [sum_remove_label d I (fun x => F (x ∘ p)) (h.sub hi)]
  conv_rhs => rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl ?_
  intro x hx
  have hsub : (S.erase i).image x ⊆ I := by
    intro a ha
    obtain ⟨j, hmem, rfl⟩ := mem_image.mp ha
    exact (mem_labels.mp hx).1 j hmem
  have hn := sum_sdiff (f := fun a => F (update (x ∘ p) i a)) hsub
  rw [hF, sum_image (mem_labels.mp hx).2.2] at hn
  simp only [he, hj]
  exact eq_neg_of_add_eq_zero_left hn

theorem labelSum_bound (d : α) (I : Finset α) (F : (ι → α) → ℝ)
    {z B : ℝ} (hz : 1 ≤ z) (hB : 0 ≤ B)
    (hF : ∀ (i : ι) (x : ι → α), ∑ a ∈ I, F (update x i a) = 0)
    (last : ∀ S p, Pattern S ∅ p → |∑ x ∈ labels d I S, F (x ∘ p)| ≤ z^S.card * B) :
    |∑ x ∈ labels d I (univ : Finset ι), F x| ≤ derangementWeight z (Fintype.card ι) * B :=
  pattern_bound (labelSum d I F) hz hB (labelSum_step d I F hF) last

theorem sum_embeddings_labels [Fintype α] (d : α) (I : Finset α) (F : (ι → α) → ℝ)
    (hoff : ∀ x : ι → α, ∀ i, x i ∉ I → F x = 0) :
    (∑ e : ι ↪ α, F e) = ∑ x ∈ labels d I (univ : Finset ι), F x := by
  classical
  calc
    _ = ∑ x ∈ labels d (univ : Finset α) (univ : Finset ι), F x := by
      refine sum_bij (fun (e : ι ↪ α) _ => (e : ι → α)) ?_ ?_ ?_ ?_
      · intro e _
        exact mem_labels.mpr ⟨fun _ _ => mem_univ _,
          fun j hj => (hj (mem_univ j)).elim, e.injective.injOn⟩
      · intro e _ e' _ he
        exact Embedding.ext (congrFun he)
      · intro x hx
        have hinj : Injective x := fun a b he =>
          (mem_labels.mp hx).2.2 (mem_univ a) (mem_univ b) he
        exact ⟨⟨x, hinj⟩, mem_univ _, rfl⟩
      · intro e _
        rfl
    _ = _ := by
      symm
      refine sum_subset ?_ ?_
      · intro x hx
        exact mem_labels.mpr ⟨fun _ _ => mem_univ _, (mem_labels.mp hx).2⟩
      · intro x hx hnx
        by_cases he : ∀ i, x i ∈ I
        · exact (hnx (mem_labels.mpr ⟨fun i _ => he i, (mem_labels.mp hx).2⟩)).elim
        obtain ⟨i, hi⟩ := not_forall.mp he
        exact hoff x i hi

end LihWang
end
