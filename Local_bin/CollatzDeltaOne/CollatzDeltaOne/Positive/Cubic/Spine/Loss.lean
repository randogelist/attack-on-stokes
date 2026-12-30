import CollatzDeltaOne.Positive.Cubic.Spine.High

/-! A word rejected for the first time at n+1 must have an excess
of odd bits in its last m+1 inverse steps. -/
noncomputable section
namespace CollatzDeltaOne.Positive.Cubic
open Finset CollatzUniformPrefixBound
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem pay_nonneg {n : ℕ} (u : Word n) (y : ℕ) : 0 ≤ pay u y := by
  unfold pay charge
  split <;> positivity

theorem K_sum (n y : ℕ) (f : ℕ → ℝ) :
    K n f y = ∑ u : Word n, if survives u then pay u y * f (point u y) else 0 := by
  unfold K atoms
  rw [sum_filter]
  refine sum_congr rfl ?_
  intro u _
  by_cases hu : survives u <;> by_cases hl : legal u y <;> simp [pay, hu, hl]

theorem trimmed_eq (n j y : ℕ) (hy : 0 < y) : trimmed n j y = K n (full j) y := by
  unfold trimmed
  rw [link_sum n j, K_sum]
  refine sum_congr rfl ?_
  intro u _
  by_cases hu : survives u
  · rw [if_pos hu, full, mul_sum]
    refine sum_congr rfl ?_
    intro z _
    rw [if_pos ((link_keep u z).mpr hu)]
    exact pay_link u z hy
  · simp only [link_keep, if_neg hu, sum_const_zero]

private theorem extend_keep (n j : ℕ) (f : ∀ t : ℕ, Word t → ℝ) :
    (∑ w : Word (n+(1+j)), if keep n (1+j) w then f _ w else 0) =
      ∑ u : Word (n+1), ∑ z : Word j,
        if survives (Fin.tail u) then f _ (link u z) else 0 := by
  induction j generalizing f with
  | zero =>
    simp [keep, link, Word, Fintype.card_fun]
  | succ j ih =>
    let g (t : ℕ) (w : Word t) := f (t+1) (firstBit t (false,w)) +
      f (t+1) (firstBit t (true,w))
    have ht (t : ℕ) (b : Bool) (w : Word t) :
        Fin.tail (firstBit t (b,w)) = w :=
      congrArg Prod.snd ((firstBit t).symm_apply_apply (b,w))
    refine Eq.trans ?_ ((ih g).trans ?_)
    · let F : Word (n+(1+j)+1) → ℝ :=
        fun w => if keep n ((1+j)+1) w then f _ w else 0
      refine (sum_cons (n+(1+j)) F).trans ?_
      refine sum_congr rfl ?_
      intro w _
      have hkeep (b : Bool) :
          keep n ((1+j)+1) (firstBit (n+(1+j)) (b,w)) ↔ keep n (1+j) w := by
        rw [keep]
        exact iff_of_eq (congrArg (keep n (1+j)) (ht (n+(1+j)) b w))
      by_cases hw : keep n (1+j) w
      · simp only [F, g, if_pos ((hkeep false).mpr hw), if_pos ((hkeep true).mpr hw),
          if_pos hw]
      · simp only [F, if_neg (mt (hkeep false).mp hw), if_neg (mt (hkeep true).mp hw),
          if_neg hw, add_zero]
    · refine sum_congr rfl ?_
      intro u _
      let H : Word (j+1) → ℝ := fun z =>
        if survives (Fin.tail u) then f _ (link u z) else 0
      refine Eq.trans ?_ (sum_cons j H).symm
      refine sum_congr rfl ?_
      intro z _
      by_cases hu : survives (Fin.tail u)
      · simp only [H, g, link_head, if_pos hu]
      · simp only [H, if_neg hu, add_zero]

private theorem lost {a m : ℕ} (u : Word a) (v : Word (m+1))
    (ha : survives (Fin.tail (link u v))) (hb : ¬ survives (link u v)) :
    survives u ∧ 9*(m+1) < 16 * wt v := by
  have ht : Fin.tail (link u v) = link u (Fin.tail v) := by
    rw [link]
    exact congrArg Prod.snd ((firstBit (a+m)).symm_apply_apply (v 0, link u (Fin.tail v)))
  have hu := link_survives u (Fin.tail v) (by rw [← ht]; exact ha)
  have hc : 16 * wt u ≤ 9 * a + 16 * 32 := by
    cases a with
    | zero => simp [wt]
    | succ a => rw [survives] at hu; exact hu.2
  refine ⟨hu, ?_⟩
  have hx : ¬ (16 * wt (link u v) ≤ 9 * (a + m + 1) + 16 * 32) := by
    intro he
    apply hb
    change survives (Fin.tail (link u v)) ∧ 16 * wt (link u v) ≤ 9 * (a+m+1) + 16 * 32
    exact ⟨ha, he⟩
  rw [link_wt] at hx
  omega

private theorem pay_triple {a b j y : ℕ} (u : Word a) (v : Word b)
    (z : Word j) (hy : 0 < y) :
    pay (link (link u v) z) y = pay u y * pay (link v z) (point u y) := by
  rw [pay_link (link u v) z hy, pay_link u v hy]
  by_cases hu : legal u y
  · rw [point_link u v hy hu, pay_link v z (point_spec hy hu).1, mul_assoc]
  · have hz : pay u y = 0 := if_neg hu
    simp only [hz, zero_mul]

private theorem diff_sum (n j y : ℕ) :
    trimmed n (1+j) y - trimmed (n+1) j y =
    ∑ w : Word (n+1), ∑ z : Word j,
      ((if survives (Fin.tail w) then pay (link w z) y else 0) -
        (if survives w then pay (link w z) y else 0)) := by
  have ha : trimmed n (1+j) y = ∑ w : Word (n+1), ∑ z : Word j,
      if survives (Fin.tail w) then pay (link w z) y else 0 :=
    extend_keep n j (fun _ w => pay w y)
  have hb : trimmed (n+1) j y = ∑ w : Word (n+1), ∑ z : Word j,
      if survives w then pay (link w z) y else 0 := by
    unfold trimmed
    rw [link_sum (n+1) j]
    simp only [link_keep, pay, charge]
  rw [ha,hb]
  simp only [sum_sub_distrib]

theorem loss_bound (a m j y : ℕ) (hy : 0 < y) :
    trimmed (a+m) (1+j) y - trimmed (a+m+1) j y ≤ K a (high (m+1) j) y := by
  have hs (f : Word (a+m+1) → ℝ) :
      (∑ w, f w) = ∑ u : Word a, ∑ v : Word (m+1), f (link u v) :=
    link_sum a (m+1) f
  rw [diff_sum, hs, K_sum]
  refine sum_le_sum ?_
  intro u _
  rw [show (if survives u then pay u y * high (m+1) j (point u y) else 0) =
    (if survives u then pay u y else 0) * high (m+1) j (point u y) by
      split <;> simp]
  simp only [high, mul_sum]
  refine sum_le_sum ?_
  intro v _
  refine sum_le_sum ?_
  intro z _
  have hn := pay_nonneg (link (link u v) z) y
  have ht := pay_triple u v z hy
  by_cases h : survives (Fin.tail (link u v)) ∧ ¬ survives (link u v)
  · obtain ⟨hu,hv⟩ := lost u v h.1 h.2
    rw [if_pos h.1, if_neg h.2, if_pos hu, if_pos hv, sub_zero, ht] <;> exact le_rfl
  · have hleft : (if survives (Fin.tail (link u v)) then pay (link (link u v) z) y else 0)
          - (if survives (link u v) then pay (link (link u v) z) y else 0) ≤ 0 := by
      apply sub_nonpos.mpr
      by_cases ha : survives (Fin.tail (link u v))
      · have hb : survives (link u v) := Classical.byContradiction fun hd => h ⟨ha,hd⟩
        rw [if_pos ha, if_pos hb] <;> exact le_rfl
      · rw [if_neg ha]
        split
        · exact hn
        · exact le_rfl
    refine hleft.trans (mul_nonneg ?_ ?_)
    · split
      · exact pay_nonneg u y
      · exact le_rfl
    · split
      · exact pay_nonneg (link v z) (point u y)
      · exact le_rfl

end CollatzDeltaOne.Positive.Cubic
end
