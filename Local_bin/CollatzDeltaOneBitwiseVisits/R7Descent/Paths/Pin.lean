-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import R7Descent.Paths.Cut

/-! The harmonic mass of starts that miss the threshold at a moderate scale. -/

@[expose] public section
namespace CollatzLocal.Power
open Finset CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide

variable {z t k j H : ℕ} {S : Finset ℕ}

private theorem one_time (hz : 128 ≤ z) (h : ∀ x ∈ S, oddCount x t = k ∧
    gain x t ≤ 1 ∧ gain x t * x ≤ z ∧ (z : ℝ) ≤ gain x t * x + 47) :
    harm S ≤ 128 / z := by
  rcases S.eq_empty_or_nonempty with h0|ne
  · rw [h0, harm, sum_empty]
    positivity
  let a := S.min' ne
  let b := S.max' ne
  have ha : a ∈ S := min'_mem S ne
  have hb : b ∈ S := max'_mem S ne
  obtain ⟨ka, ga, _, za⟩ := h a ha
  obtain ⟨kb, _, zb, _⟩ := h b hb
  have he : gain b t = gain a t := by rw [gain, gain, ka, kb]
  rw [he] at zb
  have z128 : (128 : ℝ) ≤ z := by exact_mod_cast hz
  have apos : 0 < (a : ℝ) := by
    refine Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun e => ?_)
    rw [e, Nat.cast_zero, mul_zero] at za
    linarith only [za, z128]
  have gpos := gain_pos a t
  have zpos : (0 : ℝ) < z := by linarith only [z128]
  have width : (S.card : ℝ) + a ≤ b + 1 := by
    have le := card_le_card (show S ⊆ Icc a b from fun x hx =>
      mem_Icc.mpr ⟨min'_le _ _ hx, le_max' _ _ hx⟩)
    rw [Nat.card_Icc] at le
    have hle : a ≤ b := min'_le _ _ hb
    exact_mod_cast (show S.card + a ≤ b + 1 by omega)
  have mul : (S.card : ℝ) * ((z : ℝ) - 47) ≤ 48 * (a : ℝ) := by
    calc
      _ ≤ (S.card : ℝ) * (gain a t * a) :=
        mul_le_mul_of_nonneg_left (by linarith only [za]) (by positivity)
      _ = (((S.card : ℝ) + a) * gain a t - a * gain a t) * a := by ring
      _ ≤ 48 * (a : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ apos.le
        linarith only [mul_le_mul_of_nonneg_right width gpos.le, za, zb, ga]
  calc
    harm S ≤ ∑ _x ∈ S, 1 / (a : ℝ) := by
      refine sum_le_sum fun x hx => one_div_le_one_div_of_le apos ?_
      exact Nat.cast_le.mpr (min'_le _ _ hx)
    _ = (S.card : ℝ) / a := by rw [sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ _ := by
      rw [div_le_div_iff₀ apos zpos]
      apply le_of_mul_le_mul_right _ (show 0 < (z : ℝ) - 47 by linarith only [z128])
      have room : 48 * (z : ℝ) ≤ 128 * (z - (47 : ℝ)) := by linarith only [z128]
      linarith only [mul_le_mul_of_nonneg_right mul zpos.le,
        mul_le_mul_of_nonneg_right room apos.le]

private theorem one_value (hz : 128 ≤ z) (h : ∀ x ∈ S, Tracks H x z) :
    harm S ≤ 2 ^ 23 * (H : ℝ) ^ 2 * (1 / z) := by
  classical
  unfold Tracks at h
  choose! t ht hk hg hl hu using h
  let U := range (256 * H)
  have hp : harm S ≤ U.card * ((U.card : ℝ) * (128 / z)) := by
    refine harm_total t (fun x hx => mem_range.mpr (ht x hx)) ?_
    intro s _
    refine harm_total (fun x => oddCount x s) ?_ ?_
    · intro x hx
      obtain ⟨a, b⟩ := mem_filter.mp hx
      rw [← b]
      exact mem_range.mpr (hk x a)
    intro r _
    refine one_time (t := s) (k := r) hz ?_
    intro x hx
    obtain ⟨hx, he⟩ := mem_filter.mp hx
    obtain ⟨a, b⟩ := mem_filter.mp hx
    refine ⟨he, ?_⟩
    rw [← b]
    exact ⟨hg x a, hl x a, hu x a⟩
  refine hp.trans_eq ?_
  rw [show U.card = 256 * H from card_range _]
  push_cast
  ring

theorem charge_tracks (hj : 1 ≤ j)
    (h : ∀ x ∈ S, ∃ z, 2 ^ (312 * j) ≤ z ∧ Above 27 43 (Nat.log 2 z) z ∧ Tracks H x z) :
    harm S ≤ 2 ^ 29 * (H : ℝ) ^ 2 / ((2 : ℝ) ^ j) ^ 13 := by
  classical
  choose! z hz ha htr using h
  let V := S.image z
  let u := V.sup (Nat.log 2) + 1
  have mem (x : ℕ) (hx : x ∈ S) : z x ∈ V := mem_image_of_mem z hx
  have high (y : ℕ) (hy : y ∈ V) : 2 ^ (312 * j) ≤ y ∧ Above 27 43 (Nat.log 2 y) y := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact ⟨hz x hx, ha x hx⟩
  have cost : harm V ≤ 64 / ((2 : ℝ) ^ j) ^ 13 := by
    have g (y : ℕ) (hy : y ∈ V) : Nat.log 2 y ∈ Ico (312 * j) u :=
      mem_Ico.mpr ⟨Nat.le_log_of_pow_le (by decide) (high y hy).1, Nat.lt_succ_of_le (le_sup hy)⟩
    rw [harm_groups _ g]
    refine (sum_le_sum ?_).trans (cut_cost j u)
    intro n _
    refine one_rank ?_
    intro y hy
    obtain ⟨a, b⟩ := mem_filter.mp hy
    rw [← b]
    exact ⟨lt_of_lt_of_le (by positivity) (high y a).1, rfl, (high y a).2⟩
  rw [harm_groups z mem]
  calc
    _ ≤ ∑ y ∈ V, 2 ^ 23 * (H : ℝ) ^ 2 * (1 / y) := by
      refine sum_le_sum fun y hy => one_value ?_ ?_
      · exact le_trans (by decide : 128 ≤ 2 ^ 7)
          ((Nat.pow_le_pow_right (by decide) (by omega : 7 ≤ 312 * j)).trans (high y hy).1)
      intro x hx
      obtain ⟨a, b⟩ := mem_filter.mp hx
      rw [← b]
      exact htr _ a
    _ = 2 ^ 23 * (H : ℝ) ^ 2 * harm V := by rw [harm, mul_sum]
    _ ≤ 2 ^ 23 * (H : ℝ) ^ 2 * (64 / ((2 : ℝ) ^ j) ^ 13) :=
      mul_le_mul_of_nonneg_left cost (by positivity)
    _ = _ := by ring

theorem physical (hj : 1 ≤ j) (hh : 0 < H)
    (h : ∀ x ∈ S, x < 2 ^ H ∧ Stays (2 ^ (312 * j)) (256 * H) x) :
    harm S ≤ 2 ^ 29 * (H : ℝ) ^ 2 / ((2 : ℝ) ^ j) ^ 13 :=
  charge_tracks hj (fun x hx => terminal_cut (h x hx).1 hh (h x hx).2 hj)

end CollatzLocal.Power
end
