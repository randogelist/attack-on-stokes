/- Adapted from Level.Descent.Coupling.Steering by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Coupling.Parameters
import all FrozenDescent.Coupling.Extremes

/-!
# Steering with a variable potential on the count spread

The natural-number score from Merger.Extremes contains the holding credit and
a fixed multiple of the spread. Keep just the credit. Its definition
already discards it when the extremes acquire a tie or merge.
-/

@[expose] public section

namespace Fuse.Linear
open Fuse.Steering

/-- The spread potential plus the holding credit of the active extremes. -/
noncomputable def weight (f : ℕ → ℝ) (h : ℕ → ℤ → ℕ) (A : SetP) : ℝ :=
  f (width A) + ((score h A - 2048 * width A : ℕ) : ℝ)

theorem weight_bounds {L a : ℕ} {f : ℕ → ℝ} {h : ℕ → ℤ → ℕ}
    (_hp : Potential L a f) (hh : Holding h) (A : SetP) :
    f (width A) ≤ weight f h A ∧ weight f h A ≤ f (width A) + fee (width A) := by
  unfold weight
  refine ⟨le_add_of_nonneg_right (Nat.cast_nonneg _), add_le_add le_rfl (Nat.cast_le.mpr ?_)⟩
  unfold score
  rw [Nat.add_sub_cancel_left]
  split
  · rename_i ha
    obtain ⟨hc, ht, _⟩ := Classical.choose_spec ha
    exact hh.bound (width_pos_of_untied hc ht) _
  · exact Nat.zero_le _

private theorem at_extremes (f : ℕ → ℝ) (h : ℕ → ℤ → ℕ) {A : SetP} {l u : Pt}
    (e : Extremes A l u) (hc : 2 ≤ A.card) (ht : ¬ Tied A) :
    weight f h A = f (width A) + h (width A) (offset (width A) l u) := by
  have ha : ∃ d, Active A d := ⟨_, hc, ht, l, u, e, rfl⟩
  rw [weight, score_at h e ha, Nat.add_sub_cancel_left]

private theorem at_extremes_le (f : ℕ → ℝ) (h : ℕ → ℤ → ℕ) {A : SetP} {l u : Pt}
    (e : Extremes A l u) :
    weight f h A ≤ f (width A) + h (width A) (offset (width A) l u) := by
  unfold weight
  refine add_le_add le_rfl (Nat.cast_le.mpr ?_)
  have := score_at_le h e
  omega

/-- At equal parity the two offsets have the even and odd updates in
some order. The holding identity therefore pays exactly one step. -/
private theorem credit_mean {h : ℕ → ℤ → ℕ} (hh : Holding h)
    {l u : Pt} {k : ℕ} (hk : u.1 = l.1 + k) (hpos : 0 < k)
    (hs : lift l 0 % 2 = lift u 0 % 2) :
    (h k (offset k (adv 0 l) (adv 0 u)) : ℝ) + h k (offset k (adv 1 l) (adv 1 u)) + 2 =
      2 * (h k (offset k l u) : ℝ) := by
  have cl := adv_complement l
  have cu := adv_complement u
  have heq : h k (offset k (adv 0 l) (adv 0 u)) + h k (offset k (adv 1 l) (adv 1 u)) + 2 =
      2 * h k (offset k l u) := by
    by_cases he : lift l 0 % 2 = 0
    · apply hh.mean hpos
      · simpa using offset_step hk he (show lift u 0 % 2 = 0 by omega)
      · simpa using offset_step hk (show lift l 1 % 2 = 1 by omega)
          (show lift u 1 % 2 = 1 by omega)
    · rw [Nat.add_comm (h k (offset k (adv 0 l) (adv 0 u)))]
      apply hh.mean hpos
      · simpa using offset_step hk (show lift l 1 % 2 = 0 by omega)
          (show lift u 1 % 2 = 0 by omega)
      · simpa using offset_step hk (show lift l 0 % 2 = 1 by omega)
          (show lift u 0 % 2 = 1 by omega)
  exact_mod_cast heq

/-- For untied counts, a bias of at most five percentage points
decreases the expected weight by at least one. -/
theorem steer_linear {L a : ℕ} {f : ℕ → ℝ} {h : ℕ → ℤ → ℕ}
    (hp : Potential L a f) (hh : Holding h) {A : SetP}
    (hw : width A < cap L) (hc : 2 ≤ A.card) (ht : ¬ Tied A) :
    ∃ p : ℝ, 0.45 ≤ p ∧ p ≤ 0.55 ∧
      p * weight f h (push A 0) + (1 - p) * weight f h (push A 1) + 1 ≤ weight f h A := by
  obtain ⟨l, u, e⟩ := get_extremes hc
  have e0 := next_extremes ht e 0
  have e1 := next_extremes ht e 1
  have g := gap_eq e
  have g0 := gap_eq e0
  have g1 := gap_eq e1
  rw [adv_level, adv_level] at g0 g1
  have cl := adv_complement l
  have cu := adv_complement u
  have hk := width_pos_of_untied hc ht
  by_cases hs : lift l 0 % 2 = lift u 0 % 2
  · have hw0 : width (push A 0) = width A := by omega
    have hw1 : width (push A 1) = width A := by omega
    have hmean := credit_mean hh g hk hs
    have b0 := at_extremes_le f h e0
    have b1 := at_extremes_le f h e1
    rw [hw0] at b0
    rw [hw1] at b1
    refine ⟨0.5, by norm_num, by norm_num, ?_⟩
    rw [at_extremes f h e hc ht]
    linarith only [b0, b1, hmean]
  · have b0 := (weight_bounds hp hh (push A 0)).2
    have b1 := (weight_bounds hp hh (push A 1)).2
    have ba := (weight_bounds hp hh A).1
    have hm := hp.move (width A) hk hw
    by_cases hshrink : lift l 0 % 2 = 1
    · have hw0 : width (push A 0) = width A - 1 := by omega
      have hw1 : width (push A 1) = width A + 1 := by omega
      rw [hw0] at b0
      rw [hw1] at b1
      refine ⟨0.55, by norm_num, by norm_num, ?_⟩
      linarith only [ba, b0, b1, hm]
    · have hw0 : width (push A 0) = width A + 1 := by omega
      have hw1 : width (push A 1) = width A - 1 := by omega
      rw [hw0] at b0
      rw [hw1] at b1
      refine ⟨0.45, by norm_num, by norm_num, ?_⟩
      linarith only [ba, b0, b1, hm]

end Fuse.Linear

end
