/- Adapted from Level.Descent.Coupling.Extremes by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Coupling.Particles

/-!
# Steering particles with distinct counts

Before a tie, each count changes by at most one, so the two old extremes
still realize the new width. A tie or a merger may remove the holding
credit at the new state, which only improves the upper bound.
-/

@[expose] public section

namespace Fuse
open Finset

namespace Steering

structure Extremes (A : SetP) (l h : Pt) : Prop where
  low : l ∈ A
  high : h ∈ A
  least : ∀ p ∈ A, l.1 ≤ p.1
  greatest : ∀ p ∈ A, p.1 ≤ h.1

private theorem get_extremes {A : SetP} (hc : 2 ≤ A.card) :
    ∃ l h, Extremes A l h := by
  have ha : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨l, hl, hle⟩ := exists_min_image A Prod.fst ha
  obtain ⟨h, hh, hge⟩ := exists_max_image A Prod.fst ha
  exact ⟨l, h, hl, hh, hle, hge⟩

private theorem gap_eq {A : SetP} {l h : Pt} (e : Extremes A l h) :
    h.1 = l.1 + width A := by
  have hl := le_width e.low e.high
  have hu : width A ≤ h.1 - l.1 := by
    apply width_le
    intro p hp q hq
    have hq' := e.greatest q hq
    have hp' := e.least p hp
    omega
  have := e.least h e.high
  omega

private theorem width_pos_of_untied {A : SetP} (hc : 2 ≤ A.card) (ht : ¬ Tied A) :
    0 < width A := by
  obtain ⟨p, hp, q, hq, hne⟩ := one_lt_card.mp hc
  have hdiff : p.1 ≠ q.1 := fun eq => ht ⟨p, hp, q, hq, eq, hne⟩
  have := le_width hp hq
  have := le_width hq hp
  omega

private theorem adv_mono {A : SetP} (ht : ¬ Tied A) {p q : Pt}
    (hp : p ∈ A) (hq : q ∈ A) (hle : p.1 ≤ q.1) (b : ℕ) :
    (adv b p).1 ≤ (adv b q).1 := by
  by_cases he : p = q
  · rw [he]
  have : p.1 ≠ q.1 := fun eq => ht ⟨p, hp, q, hq, eq, he⟩
  rw [adv_level, adv_level]
  omega

private theorem next_extremes {A : SetP} {l h : Pt}
    (ht : ¬ Tied A) (e : Extremes A l h) (b : ℕ) :
    Extremes (push A b) (adv b l) (adv b h) := by
  refine ⟨mem_push e.low b, mem_push e.high b, ?_, ?_⟩
  · intro y hy
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
    exact adv_mono ht e.low hp (e.least p hp) b
  · intro y hy
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
    exact adv_mono ht hp e.high (e.greatest p hp) b

def offset (k : ℕ) (l h : Pt) : ℤ := (h.2 : ℤ) - 3 ^ k * l.2

def Active (A : SetP) (d : ℤ) : Prop :=
  2 ≤ A.card ∧ ¬ Tied A ∧ ∃ l h, Extremes A l h ∧ d = offset (width A) l h

end Steering

open Steering

/-- The holding credit is used only while at least two particles remain
and no two have the same count. -/
noncomputable def score (hold : ℕ → ℤ → ℕ) (A : SetP) : ℕ := by
  classical
  exact 2048 * width A +
    if h : ∃ d, Active A d then hold (width A) (Classical.choose h) else 0

theorem score_bounds (hold : ℕ → ℤ → ℕ)
    (hb : ∀ {k : ℕ}, 0 < k → k < 2 ^ 122 → ∀ d : ℤ, hold k d ≤ 128)
    (A : SetP) (hw : width A < 2 ^ 122) :
    2048 * width A ≤ score hold A ∧ score hold A ≤ 2048 * width A + 128 := by
  unfold score
  refine ⟨Nat.le_add_right _ _, Nat.add_le_add_left ?_ _⟩
  split
  · rename_i h
    obtain ⟨hc, ht, _⟩ := Classical.choose_spec h
    exact hb (width_pos_of_untied hc ht) hw _
  · norm_num

private theorem score_at (hold : ℕ → ℤ → ℕ) {A : SetP} {l h : Pt}
    (e : Extremes A l h) (ha : ∃ d, Active A d) :
    score hold A = 2048 * width A + hold (width A) (offset (width A) l h) := by
  classical
  unfold score
  rw [dite_eq_left ha]
  obtain ⟨_, ht, u, v, he, hd⟩ := Classical.choose_spec ha
  have hu : u = l := by
    by_contra hne
    exact ht ⟨u, he.low, l, e.low, le_antisymm (he.least _ e.low) (e.least _ he.low), hne⟩
  have hv : v = h := by
    by_contra hne
    exact ht ⟨v, he.high, h, e.high,
      le_antisymm (e.greatest _ he.high) (he.greatest _ e.high), hne⟩
  rw [hd, hu, hv]

private theorem score_at_le (hold : ℕ → ℤ → ℕ) {A : SetP} {l h : Pt}
    (e : Extremes A l h) :
    score hold A ≤ 2048 * width A + hold (width A) (offset (width A) l h) := by
  classical
  by_cases ha : ∃ d, Active A d
  · exact (score_at hold e ha).le
  · unfold score
    rw [dite_eq_right ha, Nat.add_zero]
    exact Nat.le_add_right _ _

/-- When both branches have the same parity, the lift contributions
cancel in the signed offset since the count gap is k. -/
private theorem offset_step {l h : Pt} {k b a : ℕ} (hk : h.1 = l.1 + k)
    (hl : lift l b % 2 = a) (hh : lift h b % 2 = a) :
    2 * offset k (adv b l) (adv b h) =
      (3 : ℤ) ^ a * offset k l h + a - (3 : ℤ) ^ k * a := by
  have aux (p : Pt) (hp : lift p b % 2 = a) :
      2 * ((adv b p).2 : ℤ) = 3 ^ a * (lift p b : ℤ) + a := by
    have hs := adv_state p b
    rw [hp] at hs
    exact_mod_cast hs
  unfold offset
  rw [mul_sub, aux h hh, mul_left_comm (2 : ℤ) (3 ^ k), aux l hl]
  simp only [lift, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hk, pow_add]
  ring

private theorem hold_step (hold : ℕ → ℤ → ℕ)
    (hh : ∀ {k : ℕ}, 0 < k → k < 2 ^ 122 → ∀ {d u w : ℤ},
      2 * u = d → 2 * w = 3 * d + 1 - 3 ^ k → hold k u + hold k w + 2 = 2 * hold k d)
    {l h : Pt} {k : ℕ} (hk : h.1 = l.1 + k) (hpos : 0 < k) (hw : k < 2 ^ 122)
    (hs : lift l 0 % 2 = lift h 0 % 2) :
    hold k (offset k (adv 0 l) (adv 0 h)) + hold k (offset k (adv 1 l) (adv 1 h)) + 2 =
      2 * hold k (offset k l h) := by
  have cl := adv_complement l
  have ch := adv_complement h
  by_cases he : lift l 0 % 2 = 0
  · apply hh hpos hw
    · simpa using offset_step hk he (show lift h 0 % 2 = 0 by omega)
    · simpa using offset_step hk (show lift l 1 % 2 = 1 by omega)
        (show lift h 1 % 2 = 1 by omega)
  · rw [Nat.add_comm (hold k (offset k (adv 0 l) (adv 0 h)))]
    apply hh hpos hw
    · simpa using offset_step hk (show lift l 1 % 2 = 0 by omega)
        (show lift h 1 % 2 = 0 by omega)
    · simpa using offset_step hk (show lift l 0 % 2 = 1 by omega)
        (show lift h 0 % 2 = 1 by omega)

/-- At distinct counts the two complementary choices have a weighted
score at least one unit below the current score. -/
theorem steer (hold : ℕ → ℤ → ℕ)
    (hb : ∀ {k : ℕ}, 0 < k → k < 2 ^ 122 → ∀ d : ℤ, hold k d ≤ 128)
    (hh : ∀ {k : ℕ}, 0 < k → k < 2 ^ 122 → ∀ {d u w : ℤ},
      2 * u = d → 2 * w = 3 * d + 1 - 3 ^ k → hold k u + hold k w + 2 = 2 * hold k d)
    {A : SetP} (hw : width A < 2 ^ 121) (hc : 2 ≤ A.card) (ht : ¬ Tied A) :
    ∃ p : ℝ, 0.45 ≤ p ∧ p ≤ 0.55 ∧
      p * score hold (push A 0) + (1 - p) * score hold (push A 1) + 1 ≤ (score hold A : ℝ) := by
  obtain ⟨l, h, e⟩ := get_extremes hc
  have e0 := next_extremes ht e 0
  have e1 := next_extremes ht e 1
  have g := gap_eq e
  have g0 := gap_eq e0
  have g1 := gap_eq e1
  rw [adv_level, adv_level] at g0 g1
  have cl := adv_complement l
  have ch := adv_complement h
  by_cases hs : lift l 0 % 2 = lift h 0 % 2
  · have hw0 : width (push A 0) = width A := by omega
    have hw1 : width (push A 1) = width A := by omega
    have ha : ∃ d, Active A d := ⟨_, hc, ht, l, h, e, rfl⟩
    have t := hold_step hold hh g (width_pos_of_untied hc ht) (by omega) hs
    have a0 := score_at_le hold e0
    have a1 := score_at_le hold e1
    rw [hw0] at a0
    rw [hw1] at a1
    have hscore : score hold (push A 0) + score hold (push A 1) + 2 ≤ 2 * score hold A := by
      rw [score_at hold e ha]
      omega
    have hr : (score hold (push A 0) : ℝ) + score hold (push A 1) + 2 ≤
        2 * (score hold A : ℝ) := by exact_mod_cast hscore
    refine ⟨0.5, by norm_num, by norm_num, ?_⟩
    linarith only [hr]
  · have b0 := (score_bounds hold hb (push A 0) (by omega)).2
    have b1 := (score_bounds hold hb (push A 1) (by omega)).2
    have ba := (score_bounds hold hb A (by omega)).1
    by_cases hshrink : lift l 0 % 2 = 1
    · have hscore : 11 * score hold (push A 0) + 9 * score hold (push A 1) + 20 ≤
          20 * score hold A := by omega
      have hr : 11 * (score hold (push A 0) : ℝ) + 9 * (score hold (push A 1) : ℝ) + 20 ≤
          20 * (score hold A : ℝ) := by exact_mod_cast hscore
      refine ⟨0.55, by norm_num, by norm_num, ?_⟩
      linarith only [hr]
    · have hscore : 9 * score hold (push A 0) + 11 * score hold (push A 1) + 20 ≤
          20 * score hold A := by omega
      have hr : 9 * (score hold (push A 0) : ℝ) + 11 * (score hold (push A 1) : ℝ) + 20 ≤
          20 * (score hold A : ℝ) := by exact_mod_cast hscore
      refine ⟨0.45, by norm_num, by norm_num, ?_⟩
      linarith only [hr]

end Fuse

end
