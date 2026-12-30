import CollatzDeltaOne.ShortCut.Average.Spine.WordCode

/-! The parity map on a binary period is onto. -/
namespace CollatzDeltaOne.ShortCut.Average

open Finset CollatzAP CollatzUniformPrefixBound
open scoped Classical
set_option autoImplicit false

/-- The affine formula recovers the residue of the start because the
multiplier of the start is odd. -/
private theorem word_start_mod {t a b : ℕ} (he : parityWord t a = parityWord t b) :
    a ≡ b [MOD 2^t] := by
  have hz (n : ℕ) :
      3 ^ wt (parityWord t n) * n + offset (parityWord t n) ≡ 0 [MOD 2^t] := by
    rw [← parityWord_affine]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have ha := hz a
  rw [he] at ha
  have hc : Nat.Coprime (2^t) (3 ^ wt (parityWord t b)) :=
    ((show Nat.Coprime 2 3 by decide).pow_left t).pow_right _
  exact Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
    (Nat.ModEq.add_right_cancel' _ (ha.trans (hz b).symm))

theorem word_start {t : ℕ} (w : Word t) :
    ∃ a ∈ Finset.range (2^t), parityWord t a = w := by
  have hinj : Set.InjOn (parityWord t) ↑(range (2^t)) := by
    intro a ha b hb he
    exact (word_start_mod he).eq_of_lt_of_lt (mem_range.mp ha) (mem_range.mp hb)
  have him : (range (2^t)).image (parityWord t) = (univ : Finset (Word t)) := by
    refine eq_of_subset_of_card_le (subset_univ _) ?_
    rw [card_image_of_injOn hinj, card_range, card_univ]
    simp [Word, Fintype.card_fun]
  have hw : w ∈ (range (2^t)).image (parityWord t) := by
    rw [him]
    exact mem_univ _
  exact mem_image.mp hw

theorem parity_representative (t n : ℕ) :
    ∃ a ∈ Finset.range (2^t), parityWord t a = parityWord t n :=
  word_start (parityWord t n)

end CollatzDeltaOne.ShortCut.Average
