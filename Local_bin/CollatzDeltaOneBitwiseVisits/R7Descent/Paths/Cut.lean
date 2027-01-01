-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import R7Descent.Density.Harm

/-! Choosing a low point by a finite deadline. -/

@[expose] public section
namespace CollatzLocal.Power
open Finset CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide

variable {H t s x j k : ℕ}

def Stays (B D x : ℕ) : Prop := ∀ i ≤ D, B ≤ advance x i

def Tracks (H x z : ℕ) : Prop := ∃ t < 256 * H, oddCount x t < 256 * H ∧
  gain x t ≤ 1 ∧ gain x t * x ≤ z ∧ (z : ℝ) ≤ gain x t * x + 47

theorem chosen_cut {D : ℕ} (hx : x < 2 ^ H) (hh : 0 < H)
    (ha : Stays (2 ^ (312 * j)) D x)
    (hs : D = 256 * H ∨ Above 27 43 (Nat.log 2 (advance x D)) (advance x D)) (hj : 1 ≤ j) :
    ∃ t ≤ D, 2 ^ (312 * j) ≤ advance x t ∧
      Above 27 43 (Nat.log 2 (advance x t)) (advance x t) ∧ Tracks H x (advance x t) := by
  classical
  let score := fun i => (43 : ℤ) * oddCount x i - 27 * i
  let A := Icc 0 D
  have hne : A.Nonempty := ⟨0, mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩
  obtain ⟨u, hu, hm⟩ := exists_min_image A score hne
  let U := A.filter fun i => score i = score u
  have ne : U.Nonempty := ⟨u, mem_filter.mpr ⟨hu, rfl⟩⟩
  let t := U.max' ne
  obtain ⟨ht, he⟩ := mem_filter.mp (show t ∈ U from max'_mem U ne)
  have hD := (mem_Icc.mp ht).2
  have low : Low 27 43 x t := by
    intro i hi
    have hw := hm i (mem_Icc.mpr ⟨Nat.zero_le _, hi.trans hD⟩)
    unfold score at he hw
    omega
  have hp := ha t hD
  have hl : 128 ≤ advance x t := by
    exact le_trans (by decide : 128 ≤ 2 ^ 7)
      ((Nat.pow_le_pow_right (by decide) (by omega : 7 ≤ 312 * j)).trans hp)
  have ht' : 41 * t ≤ 8600 * H := by
    have h := low.elapsed (by decide) (by decide) (Nat.zero_le t) (x := x)
      (show advance x 0 < 2 ^ H from hx) (R := 0) (by simp; omega)
    omega
  have hh' := low.left (Nat.zero_le t)
  change 43 * oddCount x (t - 0) ≤ 27 * (t - 0) at hh'
  rw [Nat.sub_zero] at hh'
  have hb := low.mild (by decide) (by decide)
  have hc := low.offset (by decide) (by decide)
  have hxy : advance x t ≤ x + 47 := by
    have he' := mul_le_of_le_one_left (Nat.cast_nonneg x) hb
    exact_mod_cast (show (advance x t : ℝ) ≤ x + 47 by linarith only [hc, he'])
  have hz : Nat.log 2 (advance x t) ≤ H + 6 := by
    have hs := Nat.pow_log_le_self 2 (show advance x t ≠ 0 by omega)
    have h0 : 0 < 2 ^ H := by positivity
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    rw [pow_add]
    omega
  refine ⟨t, hD, hp, ?_, t, by omega, by omega, hb, gain_le x t, hc⟩
  intro i hi hi'
  have hw (a : ℕ) (h1 : t < a) (h2 : a ≤ D) : score t < score a := by
    have hmem : a ∈ A := mem_Icc.mpr ⟨Nat.zero_le _, h2⟩
    rw [he]
    refine lt_of_le_of_ne (hm _ hmem) fun hu' => ?_
    have hle := le_max' U a (mem_filter.mpr ⟨hmem, hu'.symm⟩)
    change a ≤ t at hle
    omega
  have he' : score t < score (t + i) := by
    by_cases hf : t + i ≤ D
    · exact hw _ (by omega) hf
    rcases hs with e|p
    · omega
    have q : advance x t ≤ 2 ^ (D - t) * advance x D := by
      have h := (bounds (advance x t) (D - t)).1
      change _ ≤ 2 ^ (D - t) * advance (advance x t) (D - t) at h
      rw [← Slide.add, Nat.add_sub_of_le hD] at h
      exact (Nat.le_mul_of_pos_left _ (by positivity)).trans h
    have hiD : Nat.log 2 (advance x t) ≤ (D - t) + Nat.log 2 (advance x D) := by
      have r := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (advance x D)
      apply Nat.le_of_lt_succ
      apply Nat.log_lt_of_lt_pow (by omega)
      rw [Nat.succ_eq_add_one, Nat.add_assoc, pow_add]
      exact q.trans_lt (Nat.mul_lt_mul_of_pos_left r (by positivity))
    have hm' := p (t + i - D) (by omega) (by omega)
    have hd' : score t ≤ score D := by
      rcases hD.eq_or_lt with e|lt
      · exact (congrArg score e).le
      · exact (hw _ lt le_rfl).le
    unfold score at hd' ⊢
    rw [show t + i = D + (t + i - D) by omega, joint]
    omega
  unfold score at he'
  rw [joint] at he'
  omega

theorem finite_cut {D : ℕ} (hx : x < 2 ^ H) (hh : 0 < H)
    (ha : Stays (2 ^ (312 * j)) D x)
    (hs : D = 256 * H ∨ Above 27 43 (Nat.log 2 (advance x D)) (advance x D)) (hj : 1 ≤ j) :
    ∃ z, 2 ^ (312 * j) ≤ z ∧ Above 27 43 (Nat.log 2 z) z ∧ Tracks H x z := by
  obtain ⟨t, _, h⟩ := chosen_cut hx hh ha hs hj
  exact ⟨advance x t, h⟩

theorem terminal_cut (hx : x < 2 ^ H) (hh : 0 < H)
    (ha : Stays (2 ^ (312 * j)) (256 * H) x) (hj : 1 ≤ j) :
    ∃ z, 2 ^ (312 * j) ≤ z ∧ Above 27 43 (Nat.log 2 z) z ∧ Tracks H x z :=
  finite_cut hx hh ha (Or.inl rfl) hj

theorem cut_cost (j u : ℕ) :
    ∑ n ∈ Ico (312 * j) u, (↑(ballot 27 43 n).card : ℝ) / 2 ^ n ≤
      64 / ((2 : ℝ) ^ j) ^ 13 := by
  refine (geometric_cost (a := 27 / 16) (r := 0.97)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _).trans ?_
  have hp : 0.97 ^ (312 * j) ≤ (1 / 2 : ℝ) ^ (13 * j) := by
    rw [show 312 * j = 24 * (13 * j) by omega, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  refine (div_le_div_of_nonneg_right hp (by norm_num : (0 : ℝ) ≤ 1 - 0.97)).trans ?_
  rw [one_div, inv_pow, ←pow_mul, Nat.mul_comm j 13]
  rw [div_le_div_iff₀ (by norm_num) (by positivity), inv_mul_cancel₀ (by positivity)]
  norm_num

end CollatzLocal.Power
end
