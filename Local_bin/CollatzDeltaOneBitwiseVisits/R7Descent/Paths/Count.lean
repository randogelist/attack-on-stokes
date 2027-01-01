-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import R7Descent.Paths.Sources

/-! An exceptional-set bound for every finite population of starting values. -/

@[expose] public section
namespace CollatzLocal.Power
open Finset CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide

open scoped Classical
variable {j k b N X : ℕ} {S : Finset ℕ}

theorem threshold_adapt (hk : threshold k 0 ≤ X) :
    ∃ u, threshold k u ≤ X ∧ X < 3 * threshold k u := by
  have ht : 0 < threshold k 0 := by unfold threshold; have := gate_pos k 0; positivity
  let u := Nat.log 3 (X / threshold k 0)
  have he : threshold k u = 3 ^ u * threshold k 0 := by
    unfold threshold
    rw [gate_eq k u]
    ring
  have hp : 0 < X / threshold k 0 := Nat.div_pos hk ht
  have hl : 3 ^ u ≤ X / threshold k 0 := Nat.pow_log_le_self _ hp.ne'
  have hu : X / threshold k 0 < 3 ^ (u + 1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ'] at hu
  exact ⟨u, he.le.trans ((Nat.le_div_iff_mul_le ht).mp hl),
    by rw [he, ← mul_assoc]; exact (Nat.div_lt_iff_lt_mul ht).mp hu⟩

theorem stranded_octave (hj : 1 ≤ j) (hk : k = 2 ^ j) (big : 2 ^ 40 ≤ k)
    (h : ∀ x ∈ S, x ∈ octave b ∧ Stranded (2 ^ (312 * j)) k x) :
    harm S ≤ 2 ^ 35 / (k : ℝ) := by
  have hp : 0 < k := by omega
  by_cases hv : threshold k 0 ≤ 2 ^ b
  · obtain ⟨u, hl, hu⟩ := threshold_adapt hv
    let good := fun x => k ≤ oddCount x (4 * k)
    let A := S.filter fun x => ¬good x
    have he := heavy_sources hj hk big hl hu (S := S.filter good) (by
      intro x hx
      obtain ⟨hx, hg⟩ := mem_filter.mp hx
      obtain ⟨ha, hb⟩ := h x hx
      rw [octave, pow_succ'] at ha
      exact ⟨ha, hb, hg⟩)
    have ho (x : ℕ) (hx : x ∈ A) : 2 ^ b ≤ x ∧ x < 2 ^ (b + 1) :=
      mem_Ico.mp (h _ (mem_filter.mp hx).1).1
    have hb : 4 * k ≤ b + 1 := by
      have hh : 2 ^ (4 * k) ≤ threshold k 0 :=
        Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide) (gate_pos ..))
      exact Nat.le_succ_of_le
        ((Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (hh.trans hv))
    have hc := few_odds big hb (S := A) (fun x hx => mem_range.mpr (ho x hx).2)
      (fun _ hx => lt_of_not_ge (mem_filter.mp hx).2)
    have hs : harm A ≤ 2 / (k : ℝ) := by
      calc
        _ ≤ ∑ _x ∈ A, 1 / (2 : ℝ) ^ b := by
          refine sum_le_sum fun x hx => one_div_le_one_div_of_le (by positivity) ?_
          exact_mod_cast (ho x hx).1
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 : (k : ℝ) ≤ (k : ℝ) ^ 16 :=
            le_self_pow₀ (by exact_mod_cast hp) (by decide)
          exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg A.card)).trans
            (hc.trans_eq (pow_succ' ..))
    rw [harm_parts S good]
    refine (add_le_add he hs).trans ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  · have hs := flags_small hj hp (S := S) (by
      intro x hx
      obtain ⟨l, g⟩ := h x hx
      have h1 := (mem_Ico.mp l).2
      rw [pow_succ'] at h1
      have hh : 3 * threshold k 0 ≤ 2 ^ (4 * k ^ 2) := gate_small big
      exact ⟨by omega, g 0 (Nat.zero_le _)⟩)
    refine hs.trans ?_
    have hpow : (2 : ℝ) ^ j = k := by exact_mod_cast hk.symm
    rw [hpow]
    push_cast
    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hp
    field_simp
    nlinarith only [one_le_pow₀ h1 (n := 8), sq_nonneg ((k : ℝ) ^ 4)]

theorem stranded_count (hj : 1 ≤ j) (hk : k = 2 ^ j) (big : 2 ^ 40 ≤ k)
    (h : ∀ x ∈ S, x ∈ octave b ∧ Stranded (2 ^ (312 * j)) k x) :
    k * S.card ≤ 2 ^ 36 * 2 ^ b := by
  have hp : 0 < k := by omega
  have hc : (S.card : ℝ) / (2 : ℝ) ^ (b + 1) ≤ harm S := by
    rw [← mul_one_div, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun x hx => one_div_le_one_div_of_le ?_ ?_
    · exact_mod_cast lt_of_lt_of_le (by positivity) (mem_Ico.mp (h x hx).1).1
    · exact_mod_cast (mem_Ico.mp (h x hx).1).2.le
  have hv := hc.trans (stranded_octave hj hk big h)
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ _ b] at hv
  exact_mod_cast (show (k : ℝ) * S.card ≤ (2 : ℝ) ^ 36 * 2 ^ b by linarith only [hv])

private theorem stranded_binary (hj : 1 ≤ j) (hk : k = 2 ^ j) (big : 2 ^ 40 ≤ k)
    (h : ∀ x ∈ S, x < 2 ^ b ∧ Stranded (2 ^ (312 * j)) k x) :
    k * S.card ≤ 2 ^ 36 * 2 ^ b := by
  induction b generalizing S with
  | zero =>
    have he : S = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨l, g⟩ := h x hx
      obtain ⟨t, ht, _⟩ := g 0 (Nat.zero_le _)
      have h1 : 2 ^ (312 * j) ≤ x := ht 0 (Nat.zero_le t)
      have h2 : 0 < 2 ^ (312 * j) := by positivity
      omega
    simp [he]
  | succ b ih =>
    let p := fun x => x < 2 ^ b
    have hl := ih (S := S.filter p) (fun x hx =>
      ⟨(mem_filter.mp hx).2, (h x (mem_filter.mp hx).1).2⟩)
    have hu := stranded_count hj hk big (b := b) (S := S.filter (fun x => ¬p x)) (by
      intro x hx
      obtain ⟨hx, he⟩ := mem_filter.mp hx
      exact ⟨mem_Ico.mpr ⟨le_of_not_gt he, (h x hx).1⟩, (h x hx).2⟩)
    rw [← card_filter_add_card_filter_not p, mul_add, pow_succ 2 b]
    omega

/-- The estimate holds simultaneously for every population size. -/
theorem exceptional (hk : k = 2^j)
    (h : ∀ x ∈ S, x < N ∧ Stranded (2 ^ (312 * j)) k x) :
    k * S.card ≤ 2 ^ 40 * N := by
  by_cases high : 2 ^ 40 ≤ k
  · rcases Nat.eq_zero_or_pos N with rfl|hp
    · have he : S = ∅ := eq_empty_of_forall_notMem (fun x hx => (Nat.not_lt_zero x) (h x hx).1)
      simp [he]
    have hj : 1 ≤ j := by
      by_contra! ht
      have : j = 0 := by omega
      rw [this, pow_zero] at hk
      omega
    have hl := stranded_binary hj hk high (b := Nat.log 2 N + 1) (S := S)
      (fun x hx => ⟨(h x hx).1.trans (Nat.lt_pow_succ_log_self (by decide) _), (h x hx).2⟩)
    have hu := Nat.pow_log_le_self 2 hp.ne'
    rw [pow_succ 2 (Nat.log 2 N)] at hl
    omega
  · have hs : S ⊆ range N := fun x hx => mem_range.mpr (h x hx).1
    exact Nat.mul_le_mul (by omega) ((card_le_card hs).trans_eq (card_range N))

end CollatzLocal.Power
end
