import CollatzDeltaOne.ShortCut.Average.Spine.Suffix
import CollatzDeltaOne.ShortCut.Average.Spine.Stopped

/-! The checkpoint predicates are functions of the parity word.
The proof also covers a requested stop that is never reached. -/
namespace CollatzDeltaOne.ShortCut.Average

open CollatzAP CollatzUniformPrefixBound
set_option autoImplicit false
set_option maxHeartbeats 600000

/-- The first p inverse bits are the last p forward bits. -/
theorem suffix_word_eq {t a b p : ℕ} (he : parityWord t a = parityWord t b)
    (hp : p ≤ t) :
    parityWord p (orbit (t-p) a) = parityWord p (orbit (t-p) b) := by
  rw [← suffix_parity a hp, ← suffix_parity b hp, he]

theorem reverseCount_invariant {t a b p : ℕ} (he : parityWord t a = parityWord t b)
    (hp : p ≤ t) : reverseCount t a p = reverseCount t b p := by
  have hw := congrArg (fun w : Word p => wt w) (suffix_word_eq he hp)
  simp only [parityWord_wt, ← eq_record] at hw
  exact hw

theorem stop_invariant {t a b : ℕ} (he : parityWord t a = parityWord t b) :
    stop t a = stop t b := by
  funext k
  unfold stop
  apply congrArg (fun S : Set ℕ => sInf S)
  ext p
  simp only [Set.mem_setOf_eq]
  by_cases hp : p ≤ t
  · rw [reverseCount_invariant he hp]
  · simp [hp]

/-- The empty set of candidates has natural infimum zero. -/
theorem stop_le_length (t n k : ℕ) : stop t n k ≤ t := by
  let S := {p : ℕ | p ≤ t ∧ k ≤ reverseCount t n p}
  change sInf S ≤ t
  by_cases hs : S.Nonempty
  · obtain ⟨p,hp⟩ := hs
    have ht : p ≤ t := hp.1
    exact (Nat.sInf_le hp).trans ht
  · rw [Set.not_nonempty_iff_eq_empty.mp hs, Nat.sInf_empty]
    exact Nat.zero_le _

private theorem affine_cancel {x y a b c : ℝ} (hb : b ≠ 0)
    (h : b*x = a*y + c) : (x - a/b*y)*b = c := by
  rw [sub_mul, mul_comm x b, mul_right_comm (a/b) y b, div_mul_cancel₀ _ hb, h]
  ring

/-- Scaling the real translation recovers the integer offset of the
forward suffix, including at the empty prefix p = 0. -/
theorem translation_scaled {t p : ℕ} (n : ℕ) (hp : p ≤ t) :
    translation t n p * (2:ℝ)^p =
      (offset (parityWord p (orbit (t-p) n)) : ℝ) := by
  have hf := parityWord_affine p (orbit (t-p) n)
  rw [← orbit_add, Nat.add_sub_of_le hp, parityWord_wt, ← eq_record] at hf
  unfold translation Inverse.factor
  apply affine_cancel (by positivity : (2:ℝ)^p ≠ 0)
  exact_mod_cast hf

theorem translation_invariant {t a b p : ℕ} (he : parityWord t a = parityWord t b)
    (hp : p ≤ t) : translation t a p = translation t b p := by
  apply mul_right_cancel₀ (by positivity : (2:ℝ)^p ≠ 0)
  rw [translation_scaled a hp, translation_scaled b hp, suffix_word_eq he hp]

theorem tests_invariant (r h : ℕ → ℕ) (j : ℕ) {t a b : ℕ}
    (he : parityWord t a = parityWord t b) : tests r h j t a ↔ tests r h j t b := by
  have hs := stop_invariant he
  have hz := translation_invariant he (stop_le_length t b (h 0))
  simp only [tests, hs, hz]

end CollatzDeltaOne.ShortCut.Average
