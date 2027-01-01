/- Adapted from Level.Descent.Coupling.CommonWord by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Coupling.Parameters

/-!
# Many simultaneous mergers with one binary word

A particle may have several possible witnesses. Count it in every
corresponding set. For a fixed word the entire set can be removed
before taking the image, since its partners lie outside it.
-/

@[expose] public section

namespace Fuse.Linear

open Finset

private theorem flight_walk (m r : ℕ) (A : SetP) (x : ℝ) :
    ∃ z, Flight A x m (A.image (walk m r)) z := by
  induction m generalizing r A x with
  | zero =>
    have he : A.image (walk 0 r) = A := by
      change A.image id = A
      exact image_id
    rw [he]
    exact ⟨x, .nil _ _⟩
  | succ m ih =>
    obtain ⟨z, hz⟩ := ih (r / 2) (push A (r % 2)) (root x (r % 2))
    have he : A.image (walk (m + 1) r) =
        (push A (r % 2)).image (walk m (r / 2)) := by
      rw [push, image_image]
      apply image_congr
      intro p _
      rw [walk, Function.comp_apply]
    rw [he]
    exact ⟨z, .cons (by omega) hz⟩

private theorem word_budget {L a k : ℕ} (s : Scale L a) (ha : a ≠ 1)
    (hc : 2 ^ 51 * L ≤ k * a) :
    2 ^ (128 * a) * (2 ^ 40 * (2 ^ 17 * a)) ≤ k := by
  have hpow : a ≤ 2 ^ a := a.lt_two_pow_self.le
  have hl := s.lower.resolve_left ha
  apply Nat.le_of_mul_le_mul_right _ s.one
  calc
    _ = 2 ^ (128 * a + 40 + 17) * (a * a) := by
      rw [pow_add 2 (128 * a + 40) 17, pow_add 2 (128 * a) 40]
      ring
    _ ≤ 2 ^ (128 * a + 40 + 17) * (2 ^ a * 2 ^ a) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hpow hpow)
    _ = 2 ^ (128 * a + 40 + 17 + (a + a)) := by
      rw [pow_add 2 (128 * a + 40 + 17) (a + a), pow_add 2 a a]
    _ ≤ 2 ^ (51 + 256 * a) := Nat.pow_le_pow_right (by decide) (by have := s.one; omega)
    _ = 2 ^ 51 * 2 ^ (256 * a) := pow_add _ _ _
    _ ≤ 2 ^ 51 * L := Nat.mul_le_mul_left _ hl
    _ ≤ k * a := hc

/-- One word simultaneously merges enough particles to pay for the word
and the subsequent reset, even when different particles share a partner. -/
theorem choose_word {L a : ℕ} (s : Scale L a) (ha : a ≠ 1) {A U : SetP}
    (hsub : U ⊆ A) (hc : 2 ^ 51 * L ≤ U.card * a)
    (h : ∀ p ∈ U, ∃ q ∈ A, q ∉ U ∧ Can a p q) (x : ℝ) :
    ∃ B z, Flight A x (128 * a) B z ∧ B.card + 2 ^ 40 * (2 ^ 17 * a) ≤ A.card := by
  classical
  let V (r : ℕ) := U.filter fun p =>
    ∃ q ∈ A, q ∉ U ∧ walk (128 * a) r p = walk (128 * a) r q
  have hcover : U ⊆ (range (2 ^ (128 * a))).biUnion V := by
    intro p hp
    obtain ⟨q, hq, hnu, r, hr, he⟩ := h p hp
    exact mem_biUnion.mpr ⟨r, mem_range.mpr hr, mem_filter.mpr ⟨hp, q, hq, hnu, he⟩⟩
  obtain ⟨r, _, hmax⟩ := exists_max_image (range (2 ^ (128 * a)))
    (fun j => (V j).card) ⟨0, mem_range.mpr (by positivity)⟩
  have hsize : 2 ^ 40 * (2 ^ 17 * a) ≤ (V r).card := by
    have hub := (card_le_card hcover).trans
      (card_biUnion_le_card_mul _ V (V r).card hmax)
    rw [card_range] at hub
    exact Nat.le_of_mul_le_mul_left ((word_budget s ha hc).trans hub) (by positivity)
  have hv : V r ⊆ U := filter_subset _ _
  let f := walk (128 * a) r
  have himage : A.image f ⊆ (A \ V r).image f := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
    by_cases hpr : p ∈ V r
    · obtain ⟨q, hq, hqu, he⟩ := (mem_filter.mp hpr).2
      exact mem_image.mpr ⟨q, mem_sdiff.mpr ⟨hq, fun hqv => hqu (hv hqv)⟩, he.symm⟩
    · exact mem_image.mpr ⟨p, mem_sdiff.mpr ⟨hp, hpr⟩, rfl⟩
  obtain ⟨z, hz⟩ := flight_walk (128 * a) r A x
  refine ⟨A.image f, z, hz, ?_⟩
  have hd : (A.image f).card ≤ (A \ V r).card := (card_le_card himage).trans card_image_le
  exact (Nat.add_le_add hd hsize).trans_eq (card_sdiff_add_card_eq_card (hv.trans hsub))

end Fuse.Linear

end
