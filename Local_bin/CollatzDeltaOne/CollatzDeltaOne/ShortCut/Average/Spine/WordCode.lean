import CollatzDeltaOne.ShortCut.Average.Spine.Terminal

/-! A forward parity word determines the endpoint modulo the ternary
power indexed by its odd count. Knowing the exact endpoint as well
determines the start. -/
namespace CollatzDeltaOne.ShortCut.Average

open CollatzAP CollatzUniformPrefixBound
set_option autoImplicit false

theorem word_congruence {t a b k : ℕ} (ha : Inverse.odds t a = k)
    (he : parityWord t a = parityWord t b) :
    orbit t a ≡ orbit t b [MOD 3^k] := by
  have hw : wt (parityWord t a) = k := by
    rw [parityWord_wt, ← eq_record, ha]
  have hc : Nat.Coprime (3^k) (2^t) :=
    ((show Nat.Coprime 3 2 by decide).pow_left k).pow_right t
  have hz (n : ℕ) : 3^k * n ≡ 0 [MOD 3^k] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have hm : 2^t * orbit t a ≡ 2^t * orbit t b [MOD 3^k] := by
    rw [parityWord_affine t a, parityWord_affine t b, ← he, hw]
    exact ((hz a).trans (hz b).symm).add_right _
  exact Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one hm

theorem word_data {t n k : ℕ} (ho : Inverse.odds t n = k)
    (hn : n % 2 = 1) (ht : 0 < t) :
    wt (parityWord t n) = k ∧ ∃ i : Fin t, i.val = 0 ∧ parityWord t n i = true := by
  constructor
  · rw [parityWord_wt, ← eq_record, ho]
  · refine ⟨⟨0, ht⟩, rfl, ?_⟩
    change decide (n % 2 ≠ 0) = true
    simp [hn]

theorem same_word_node {t a b : ℕ} (h : orbit t a = orbit t b)
    (he : parityWord t a = parityWord t b) : a = b := by
  have ha := parityWord_affine t a
  rw [h, he] at ha
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ wt (parityWord t b))
    (Nat.add_right_cancel (ha.symm.trans (parityWord_affine t b)))

end CollatzDeltaOne.ShortCut.Average
