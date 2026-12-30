import CollatzReciprocal20.Spine.Histogram

/-!
The bit numbered zero is the final parity of the orbit segment. Its
contribution to the scaled numerator is 2^(t-1) times that bit, and
its factor of 3 multiplies the whole earlier segment. All 2^t reverse
words occur exactly once for each prescribed starting residue modulo 3.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace CollatzRS20
open Finset CollatzAP

abbrev BWord (t : ℕ) := Fin t → Fin 2

def wordTail {t : ℕ} (w : BWord (t+1)) : BWord t := fun i => w i.succ

def wordOnes : {t : ℕ} → BWord t → ℕ
  | 0, _ => 0
  | t+1, w => wordOnes (wordTail w) + (w 0).val

/-- The integer 2^t Z_t of Appendix A, before modular reduction. -/
def wordNum : {t : ℕ} → BWord t → ℕ
  | 0, _ => 0
  | t+1, w => 3 ^ (w 0).val * wordNum (wordTail w) + 2^t * (w 0).val

theorem wordOnes_le {t : ℕ} (w : BWord t) : wordOnes w ≤ t := by
  induction t with
  | zero => exact Nat.le_refl 0
  | succ t ih =>
    rw [wordOnes]
    exact Nat.add_le_add (ih (wordTail w)) (Nat.le_of_lt_succ (w 0).isLt)

def parityWord (t a : ℕ) : BWord t := fun i =>
  ⟨orbit (t - (i.val+1)) a % 2, Nat.mod_lt _ (by decide)⟩

theorem parityWord_head (t a : ℕ) :
    (parityWord (t+1) a 0).val = orbit t a % 2 := by
  simp [parityWord]

theorem parityWord_tail (t a : ℕ) :
    wordTail (parityWord (t+1) a) = parityWord t a := by
  funext i
  apply Fin.ext
  change orbit (t+1 - (i.val+1+1)) a % 2 = orbit (t - (i.val+1)) a % 2
  rw [show t+1 - (i.val+1+1) = t - (i.val+1) by omega]

theorem wordOnes_parityWord (t a : ℕ) :
    wordOnes (parityWord t a) = oddCount t a := by
  induction t with
  | zero => rfl
  | succ t ih => rw [wordOnes, parityWord_head, parityWord_tail, ih] <;> rfl

private theorem word_step (n : ℕ) :
    2 * H n = 3 ^ (n % 2) * n + n % 2 := by
  by_cases he : n % 2 = 0
  · simp [H, he] <;> omega
  · have ho : n % 2 = 1 := by omega
    simp [H, ho] <;> omega

theorem word_affine (t a : ℕ) :
    2^t * orbit t a = 3 ^ oddCount t a * a + wordNum (parityWord t a) := by
  induction t with
  | zero => simp [oddCount, wordNum]
  | succ t ih =>
    rw [wordNum, parityWord_head, parityWord_tail, oddCount, pow_add (3 : ℕ)]
    calc
      _ = 2^t * (2 * H (orbit t a)) := by rw [pow_succ, Nat.mul_assoc, orbit_succ]
      _ = 3 ^ (orbit t a % 2) * (2^t * orbit t a) + 2^t * (orbit t a % 2) := by
        rw [word_step]
        ring
      _ = _ := by rw [ih]; ring

private theorem word_three_odd (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ]; omega

/-- Equal reverse words force dyadic divisibility of the starting gap. -/
theorem parityWord_gap {t a b : ℕ} (hw : parityWord t a = parityWord t b)
    (hab : a ≤ b) : ∃ q : ℕ, b = a + 2 ^ t * q := by
  induction t with
  | zero => exact ⟨b-a, by rw [pow_zero, one_mul, Nat.add_sub_of_le hab]⟩
  | succ t ih =>
    have ht := congrArg (@wordTail t) hw
    rw [parityWord_tail, parityWord_tail] at ht
    obtain ⟨q,hq⟩ := ih ht
    have hh : (parityWord (t+1) a 0).val = (parityWord (t+1) b 0).val :=
      congrArg (fun w : BWord (t+1) => (w 0).val) hw
    rw [parityWord_head, parityWord_head, hq, (oddCount_lift t a q).2] at hh
    have hm := Nat.mul_mod (3 ^ oddCount t a) q 2
    rw [word_three_odd, one_mul, Nat.mod_mod] at hm
    have he : q = 2 * (q/2) := by omega
    exact ⟨q/2, by rw [pow_succ, Nat.mul_assoc, ← he, hq]⟩

private theorem word_two_unit (t : ℕ) : 2 ^ t % 3 ≠ 0 := by
  induction t with
  | zero => decide
  | succ t ih => rw [pow_succ]; omega

private theorem word_class_ordered {t i k : ℕ} (hk : k < period t)
    (hik : i ≤ k) (hw : parityWord t (i+1) = parityWord t (k+1))
    (hc : (i+1)%3 = (k+1)%3) : i = k := by
  obtain ⟨q,hq⟩ := parityWord_gap hw (by omega)
  unfold period at hk
  have hql : q < 3 := by
    by_contra! h
    have := Nat.mul_le_mul_left (2 ^ t) h
    omega
  have hp := word_two_unit t
  interval_cases q <;> omega

def wordClass (t i : ℕ) : BWord t × ℕ := (parityWord t (i+1), (i+1)%3)

theorem wordClass_inj (t : ℕ) : Set.InjOn (wordClass t) ↑(range (period t)) := by
  intro i hi k hk he
  have hw : parityWord t (i+1) = parityWord t (k+1) := congrArg Prod.fst he
  have hc : (i+1)%3 = (k+1)%3 := congrArg Prod.snd he
  rcases le_total i k with hik | hki
  · exact word_class_ordered (mem_range.mp hk) hik hw hc
  · exact (word_class_ordered (mem_range.mp hi) hki hw.symm hc.symm).symm

theorem wordClass_image (t : ℕ) :
    (range (period t)).image (wordClass t) = (univ : Finset (BWord t)) ×ˢ range 3 := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_univ _, mem_range.mpr (Nat.mod_lt (i+1) (by decide : 0 < 3))⟩
  · rw [card_image_of_injOn (wordClass_inj t), card_product, card_univ]
    simp only [card_range, BWord, Fintype.card_fun, Fintype.card_fin, period]
    exact (Nat.mul_comm _ _).le

/-- Joint counting identity for a complete period, including the empty word. -/
theorem sum_word_class (t : ℕ) (f : BWord t → ℕ → ℕ) :
    (∑ i ∈ range (period t), f (parityWord t (i+1)) ((i+1)%3)) =
      ∑ w : BWord t, ∑ c ∈ range 3, f w c := by
  calc
    _ = ∑ p ∈ (range (period t)).image (wordClass t), f p.1 p.2 := by
      rw [sum_image (wordClass_inj t)] <;> rfl
    _ = _ := by rw [wordClass_image, sum_product]

end CollatzRS20
