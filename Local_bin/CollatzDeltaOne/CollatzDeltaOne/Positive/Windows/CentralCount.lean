import CollatzDeltaOne.Positive.Windows.Energy

/-!
For a central pair, the sum h belongs to a band about n/2. For each
such h, the first coordinate i belongs to a band about a/2.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Central
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private theorem band_card (S : Finset ℕ) {c r : ℝ} (hr : 0 ≤ r)
    (hs : ∀ j ∈ S, |2*(j:ℝ)-c| ≤ r) : (S.card:ℝ) ≤ r+1 := by
  by_cases hn : S.Nonempty
  · let i := S.min' hn
    let j := S.max' hn
    have hi : i ∈ S := S.min'_mem hn
    have hj : j ∈ S := S.max'_mem hn
    have hij : i ≤ j := S.min'_le j hj
    have hsub : S ⊆ Icc i j := by
      intro k hk
      exact mem_Icc.mpr ⟨S.min'_le k hk, S.le_max' k hk⟩
    have hc := card_le_card hsub
    rw [Nat.card_Icc] at hc
    have hc' : (S.card:ℝ) + (i:ℝ) ≤ (j:ℝ) + 1 := by
      exact_mod_cast (show S.card + i ≤ j + 1 by omega)
    linarith only [hc', (abs_le.mp (hs i hi)).1, (abs_le.mp (hs j hj)).2]
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero]
    exact add_nonneg hr zero_le_one

theorem count {n a b : ℕ} (hab : a+b=n) {w A B : ℝ} (hw : 1 ≤ w)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (F : ℕ → ℕ → ℝ)
    (hf : ∀ h ≤ n, ∀ i ≤ h, F h i ≤ B +
      if |2*(i:ℝ)-(a:ℝ)| ≤ 2*w ∧ |2*((h-i:ℕ):ℝ)-(b:ℝ)| ≤ 2*w then A else 0) :
    (∑ h ∈ range (n+1), ∑ i ∈ range (h+1), F h i) ≤
      ((n:ℝ)+1)^2 * B + 18*w^2*A := by
  let active (h i : ℕ) :=
    |2*(i:ℝ)-(a:ℝ)| ≤ 2*w ∧ |2*((h-i:ℕ):ℝ)-(b:ℝ)| ≤ 2*w
  let band (h : ℕ) := |2*(h:ℝ)-(n:ℝ)| ≤ 4*w
  have hw0 : 0 ≤ w := zero_le_one.trans hw
  have hsum : (a:ℝ)+(b:ℝ) = (n:ℝ) := by exact_mod_cast hab
  have in_band (h i : ℕ) (hi : i ≤ h) (hp : active h i) : band h := by
    have hd : ((h-i:ℕ):ℝ) = (h:ℝ)-(i:ℝ) := Nat.cast_sub hi
    obtain ⟨hl,hu⟩ := abs_le.mp hp.1
    obtain ⟨hl',hu'⟩ := abs_le.mp hp.2
    unfold band
    exact abs_le.mpr ⟨by linarith only [hsum, hd, hl, hl'],
      by linarith only [hsum, hd, hu, hu']⟩
  have row (h : ℕ) (hh : h ≤ n) :
      (∑ i ∈ range (h+1), F h i) ≤ ((n:ℝ)+1)*B +
        if band h then 3*w*A else 0 := by
    let T := (range (h+1)).filter (active h)
    have hT : (T.card:ℝ) * A ≤ if band h then 3*w*A else 0 := by
      by_cases hq : band h
      · rw [if_pos hq]
        have ht : (T.card:ℝ) ≤ 2*w+1 :=
          band_card T (c := (a:ℝ)) (r := 2*w) (by positivity) (fun _ hi => (mem_filter.mp hi).2.1)
        exact mul_le_mul_of_nonneg_right (by linarith only [ht, hw]) ha
      · rw [if_neg hq]
        have he : T = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro i hi
          obtain ⟨hi', hp⟩ := mem_filter.mp hi
          exact hq (in_band h i (Nat.le_of_lt_succ (mem_range.mp hi')) hp)
        simp [he]
    calc
      _ ≤ ∑ i ∈ range (h+1), (B + if active h i then A else 0) := by
        refine sum_le_sum ?_
        intro i hi
        simpa only [active] using hf h hh i (Nat.le_of_lt_succ (mem_range.mp hi))
      _ = ((h:ℝ)+1)*B + (T.card:ℝ)*A := by
        unfold T
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        refine congrArg (fun x : ℝ => ((h:ℝ)+1)*B + x) ?_
        have ht : (∑ i ∈ (range (h+1)).filter (active h), A) =
            ∑ i ∈ range (h+1), if active h i then A else 0 :=
          Finset.sum_filter (active h) (fun _ => A)
        exact ht.symm.trans (by rw [sum_const, nsmul_eq_mul])
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr hh) le_rfl) hb) hT
  let H := (range (n+1)).filter band
  have hH : (H.card:ℝ) ≤ 6*w := by
    have ht : (H.card:ℝ) ≤ 4*w+1 :=
      band_card H (c := (n:ℝ)) (r := 4*w) (by positivity) (fun _ hh => (mem_filter.mp hh).2)
    linarith only [ht, hw]
  calc
    _ ≤ ∑ h ∈ range (n+1), (((n:ℝ)+1)*B + if band h then 3*w*A else 0) :=
      sum_le_sum (fun h hh => row h (Nat.le_of_lt_succ (mem_range.mp hh)))
    _ = ((n:ℝ)+1)^2 * B + (H.card:ℝ)*(3*w*A) := by
      unfold H
      simp only [sum_add_distrib, ← sum_filter, sum_const, card_range,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring
    _ ≤ _ := by
      refine add_le_add le_rfl ?_
      exact (mul_le_mul_of_nonneg_right hH (by positivity : 0 ≤ 3*w*A)).trans_eq (by ring)

end CollatzDeltaOne.Positive.Windows.Central
end
