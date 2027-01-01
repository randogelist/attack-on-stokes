import CollatzDeltaOne.Positive.Windows.CentralCount

/-!
The central pairs inject into the product of the two coordinate bands
by sending (h,i) to (i,h-i). Each band has at most 2*w+1 elements.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Tight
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

theorem count {n a b : ℕ} (hab : a+b=n) {w A B : ℝ} (hw : 100 ≤ w)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (F : ℕ → ℕ → ℝ)
    (hf : ∀ h ≤ n, ∀ i ≤ h, F h i ≤ B +
      if |2*(i:ℝ)-(a:ℝ)| ≤ 2*w ∧ |2*((h-i:ℕ):ℝ)-(b:ℝ)| ≤ 2*w then A else 0) :
    (∑ h ∈ range (n+1), ∑ i ∈ range (h+1), F h i) ≤
      ((n:ℝ)+1)^2 * B + (41:ℝ)/10*w^2*A := by
  clear hab
  let active (h i : ℕ) :=
    |2*(i:ℝ)-(a:ℝ)| ≤ 2*w ∧ |2*((h-i:ℕ):ℝ)-(b:ℝ)| ≤ 2*w
  let T (h : ℕ) := (range (h+1)).filter (active h)
  let S : Finset (Sigma fun _ : ℕ => ℕ) := (range (n+1)).sigma T
  let I : Finset ℕ := (range (n+1)).filter (fun i : ℕ => |2*(i:ℝ)-(a:ℝ)| ≤ 2*w)
  let J : Finset ℕ := (range (n+1)).filter (fun j : ℕ => |2*(j:ℝ)-(b:ℝ)| ≤ 2*w)
  have hc : S.card ≤ (I ×ˢ J).card := by
    refine card_le_card_of_injOn (fun p : (Sigma fun _ : ℕ => ℕ) => (p.2, p.1-p.2)) ?_ ?_
    · rintro ⟨h,i⟩ hp
      change (⟨h,i⟩ : Sigma fun _ : ℕ => ℕ) ∈ S at hp
      obtain ⟨hh, ht⟩ := mem_sigma.mp hp
      have hh' : h ≤ n := Nat.le_of_lt_succ (mem_range.mp hh)
      have hi : i ≤ h := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp ht).1)
      have ha' : active h i := (mem_filter.mp ht).2
      change (i,h-i) ∈ I ×ˢ J
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), ha'.1⟩,
        mem_filter.mpr ⟨mem_range.mpr (by omega), ha'.2⟩⟩
    · rintro ⟨h,i⟩ hp ⟨k,j⟩ hq he
      change (⟨h,i⟩ : Sigma fun _ : ℕ => ℕ) ∈ S at hp
      change (⟨k,j⟩ : Sigma fun _ : ℕ => ℕ) ∈ S at hq
      have hi : i ≤ h :=
        Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (mem_sigma.mp hp).2).1)
      have hj : j ≤ k :=
        Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (mem_sigma.mp hq).2).1)
      change (i,h-i) = (j,k-j) at he
      obtain ⟨hij, hsub⟩ := Prod.mk.inj he
      have hhk : h = k := by omega
      subst j
      subst k
      rfl
  have hw0 : 0 ≤ w := by linarith only [hw]
  have hI : (I.card:ℝ) ≤ 2*w+1 :=
    band_card I (c := (a:ℝ)) (r := 2*w) (by positivity) (fun _ hi => (mem_filter.mp hi).2)
  have hJ : (J.card:ℝ) ≤ 2*w+1 :=
    band_card J (c := (b:ℝ)) (r := 2*w) (by positivity) (fun _ hj => (mem_filter.mp hj).2)
  have hS : (S.card:ℝ) ≤ (41:ℝ)/10*w^2 := by
    rw [card_product] at hc
    calc
      _ ≤ (I.card:ℝ) * (J.card:ℝ) := by exact_mod_cast hc
      _ ≤ (2*w+1) * (2*w+1) := mul_le_mul hI hJ (by positivity) (by positivity)
      _ ≤ _ := by nlinarith only [hw, mul_nonneg (sub_nonneg.mpr hw) hw0]
  have row (h : ℕ) (hh : h ≤ n) :
      (∑ i ∈ range (h+1), F h i) ≤ ((n:ℝ)+1)*B + ((T h).card:ℝ)*A := by
    calc
      _ ≤ ∑ i ∈ range (h+1), (B + if active h i then A else 0) := by
        refine sum_le_sum ?_
        intro i hi
        simpa only [active] using hf h hh i (Nat.le_of_lt_succ (mem_range.mp hi))
      _ = ((h:ℝ)+1)*B + ((T h).card:ℝ)*A := by
        unfold T
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        refine congrArg (fun x : ℝ => ((h:ℝ)+1)*B + x) ?_
        have ht : (∑ i ∈ (range (h+1)).filter (active h), A) =
            ∑ i ∈ range (h+1), if active h i then A else 0 :=
          Finset.sum_filter (active h) (fun _ => A)
        exact ht.symm.trans (by rw [sum_const, nsmul_eq_mul])
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr hh) le_rfl) hb) le_rfl
  calc
    _ ≤ ∑ h ∈ range (n+1), (((n:ℝ)+1)*B + ((T h).card:ℝ)*A) :=
      sum_le_sum (fun h hh => row h (Nat.le_of_lt_succ (mem_range.mp hh)))
    _ = ((n:ℝ)+1)^2 * B + (S.card:ℝ)*A := by
      unfold S
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
        card_sigma, Nat.cast_sum, ← sum_mul]
      ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hS ha)

end CollatzDeltaOne.Positive.Windows.Tight
end
