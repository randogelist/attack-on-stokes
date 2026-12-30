import CollatzUniformPrefixBound.Spine.Block

/-!
Under the fair word law, crossing count k for the first time at the
head of the forward word consumes exactly the loss of mass below k.
This orientation reads inverse time from the tail towards the head.
-/

namespace CollatzDeltaOne.ShortCut.Average

open Finset CollatzUniformPrefixBound
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

def hitWords (t k : ℕ) : Finset (Word t) :=
  Finset.univ.filter (fun w => wt w = k ∧ ∃ i : Fin t, i.val = 0 ∧ w i = true)

private def belowWords (t k : ℕ) : Finset (Word t) :=
  Finset.univ.filter (fun w => wt w < k)

private theorem hit_head {t : ℕ} (b : Bool) (w : Word t) :
    (∃ i : Fin (t+1), i.val = 0 ∧ firstBit t (b,w) i = true) ↔ b = true := by
  have he : firstBit t (b,w) 0 = b :=
    congrArg Prod.fst ((firstBit t).symm_apply_apply (b,w))
  constructor
  · rintro ⟨i,hi,hb⟩
    have hz : i = 0 := Fin.ext hi
    rw [hz, he] at hb
    exact hb
  · intro hb
    exact ⟨0, rfl, he.trans hb⟩

private theorem as_sum {t : ℕ} (p : Word t → Prop) [DecidablePred p] :
    (univ.filter p).card = ∑ w : Word t, if p w then (1:ℕ) else 0 := by
  calc
    _ = ∑ _w ∈ univ.filter p, (1:ℕ) := by simp
    _ = _ := by rw [sum_filter]

/-- Every shorter word below k has two continuations. Each continuation
either stays below k or reaches it with a true head bit. -/
private theorem hit_count (t k : ℕ) :
    (hitWords (t+1) k).card + (belowWords (t+1) k).card =
      2 * (belowWords t k).card := by
  unfold hitWords belowWords
  rw [as_sum, as_sum, as_sum, CollatzUniformPrefixBound.sum_cons t,
    CollatzUniformPrefixBound.sum_cons t, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  have hfalse : (false = true) ↔ False := by decide
  simp only [wt_head, hit_head, Bool.toNat_false, Bool.toNat_true, add_zero,
    hfalse, and_false, eq_self_iff_true, and_true, if_false, zero_add]
  split_ifs <;> omega

private theorem hit_step (t k : ℕ) :
    ((hitWords (t+1) k).card : ℝ) / (2:ℝ)^(t+1) +
      ((belowWords (t+1) k).card : ℝ) / (2:ℝ)^(t+1) =
      ((belowWords t k).card : ℝ) / (2:ℝ)^t := by
  rw [← add_div, ← Nat.cast_add, hit_count, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  field_simp <;> ring

private theorem hit_prefix (k m : ℕ) :
    (∑ t ∈ range (m+1), ((hitWords t k).card : ℝ) / (2:ℝ)^t) +
      ((belowWords m k).card : ℝ) / (2:ℝ)^m ≤ 1 := by
  induction m with
  | zero =>
    have he : hitWords 0 k = ∅ := by
      unfold hitWords
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨_,_,i,_⟩ := mem_filter.mp hw
      exact Fin.elim0 i
    have hc : (belowWords 0 k).card ≤ 1 := by
      simpa [Word, Fintype.card_fun] using card_le_univ (belowWords 0 k)
    have hr : ((belowWords 0 k).card : ℝ) ≤ 1 := by exact_mod_cast hc
    rw [sum_range_succ, he]
    simpa using hr
  | succ m ih =>
    rw [sum_range_succ, add_assoc, hit_step]
    exact ih

theorem hitWords_budget (k m : ℕ) :
    (∑ t ∈ Finset.Ico k m, ((hitWords t k).card : ℝ) / (2:ℝ)^t) ≤ 1 := by
  calc
    _ ≤ ∑ t ∈ range (m+1), ((hitWords t k).card : ℝ) / (2:ℝ)^t := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro t ht
        exact mem_range.mpr (lt_trans (mem_Ico.mp ht).2 (Nat.lt_succ_self m))
      · intro t _ _
        positivity
    _ ≤ _ := (le_add_of_nonneg_right (show (0:ℝ) ≤
      ((belowWords m k).card : ℝ) / (2:ℝ)^m by positivity)).trans (hit_prefix k m)

end
end CollatzDeltaOne.ShortCut.Average
