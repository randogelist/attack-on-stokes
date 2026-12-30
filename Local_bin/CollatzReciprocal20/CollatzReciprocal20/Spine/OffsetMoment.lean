import CollatzReciprocal20.Spine.Word
import CollatzReciprocal20.Spine.Decay

/-!
BXM.3, the prefix bounds, entirely in integer counts. Each reversed
word of length m has mass 1/2^m. Its real offset is wordNum w / 2^m.
The first moment bounds the energy of the entire prefix measure.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace CollatzRS20
open Finset CollatzAP

def prefixCons {m : ℕ} (b : Fin 2) (w : BWord m) : BWord (m+1) :=
  fun i => Fin.cases (motive := fun _ => Fin 2) b (fun j => w j) i

theorem prefixCons_head {m : ℕ} (b : Fin 2) (w : BWord m) :
    prefixCons b w 0 = b := by simp [prefixCons]

theorem prefixCons_tail {m : ℕ} (b : Fin 2) (w : BWord m) :
    wordTail (prefixCons b w) = w := by
  funext i
  simp [prefixCons, wordTail]

def prefixEquiv (m : ℕ) : Fin 2 × BWord m ≃ BWord (m+1) where
  toFun p := prefixCons p.1 p.2
  invFun w := (w 0, wordTail w)
  left_inv p := by
    rcases p with ⟨b,w⟩
    exact Prod.ext (prefixCons_head b w) (prefixCons_tail b w)
  right_inv w := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact prefixCons_head _ _
    · simp [prefixCons, wordTail]

theorem prefixCons_num {m : ℕ} (b : Fin 2) (w : BWord m) :
    wordNum (prefixCons b w) = 3 ^ b.val * wordNum w + 2 ^ m * b.val := by
  rw [wordNum, prefixCons_head, prefixCons_tail]

theorem prefixCard (m : ℕ) : Fintype.card (BWord m) = 2 ^ m := by
  simp [BWord, Fintype.card_fun]

theorem prefixMomentStep (m : ℕ) :
    (∑ w : BWord (m+1), wordNum w) =
      4 * (∑ w : BWord m, wordNum w) + 2 ^ m * 2 ^ m := by
  have he : (∑ w : BWord (m+1), wordNum w) =
      ∑ p : Fin 2 × BWord m, wordNum (prefixCons p.1 p.2) :=
    ((prefixEquiv m).sum_comp (fun w : BWord (m+1) => wordNum w)).symm
  rw [he, Fintype.sum_prod_type, Fin.sum_univ_two, ← sum_add_distrib]
  calc
    _ = ∑ w : BWord m, (4 * wordNum w + 2 ^ m) := by
      refine sum_congr rfl ?_
      intro w _
      change wordNum (prefixCons 0 w) + wordNum (prefixCons 1 w) = _
      rw [prefixCons_num, prefixCons_num]
      change 3 ^ (0 : ℕ) * wordNum w + 2 ^ m * 0 +
        (3 ^ (1 : ℕ) * wordNum w + 2 ^ m * 1) = _
      ring
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, prefixCard, nsmul_eq_mul] <;> simp

/-- Exact first moment E[Z_m] = m/4 after clearing both denominators. -/
theorem wordNum_moment (m : ℕ) :
    4 * (∑ w : BWord m, wordNum w) = m * (2 ^ m) ^ 2 := by
  induction m with
  | zero => simp [wordNum]
  | succ m ih =>
    rw [prefixMomentStep, ih, pow_succ 2 m]
    ring

private theorem parityWord_num_ordered {m a b : ℕ} (hab : a ≤ b)
    (hc : wordOnes (parityWord m a) = wordOnes (parityWord m b))
    (hn : wordNum (parityWord m a) = wordNum (parityWord m b)) :
    parityWord m a = parityWord m b := by
  rw [wordOnes_parityWord, wordOnes_parityWord] at hc
  have hd : 2 ^ m ∣ 3 ^ oddCount m a * (b-a) := by
    have hh : 3 ^ oddCount m a * (b-a) = 2^m * orbit m b - 2^m * orbit m a := by
      rw [word_affine, word_affine, Nat.mul_sub, hc, hn]
      omega
    rw [hh, ← Nat.mul_sub]
    exact dvd_mul_right _ _
  have hp : Nat.Coprime (2^m) (3 ^ oddCount m a) :=
    ((show Nat.Coprime 2 3 by decide).pow_left m).pow_right _
  obtain ⟨q,hq⟩ := hp.dvd_of_dvd_mul_left hd
  have hb : b = a + 2 ^ m * q := by omega
  rw [hb]
  funext i
  apply Fin.ext
  let j := m - (i.val + 1)
  have hj : j + 1 ≤ m := by dsimp [j]; omega
  obtain ⟨k,hk⟩ := (pow_dvd_pow (2 : ℕ) hj)
  have hr : 2 ^ m * q = 2 ^ j * (2 * (k*q)) := by rw [hk, pow_succ]; ring
  change orbit j a % 2 = orbit j (a + 2 ^ m * q) % 2
  rw [hr, (oddCount_lift j a (2 * (k*q))).2,
    show 3 ^ oddCount j a * (2 * (k*q)) = 2 * (3 ^ oddCount j a * k * q) by ring]
  omega

private theorem exists_parityWord {m : ℕ} (w : BWord m) :
    ∃ a : ℕ, parityWord m a = w := by
  have hw : (w, 0) ∈ (range (period m)).image (wordClass m) := by
    rw [wordClass_image]
    exact mem_product.mpr ⟨mem_univ _, mem_range.mpr (by decide : (0 : ℕ) < 3)⟩
  obtain ⟨i, _, hi⟩ := mem_image.mp hw
  exact ⟨i+1, congrArg Prod.fst hi⟩

/-- At fixed odd count the scaled offset determines the word. -/
theorem wordNum_injective {m : ℕ} {u v : BWord m}
    (hc : wordOnes u = wordOnes v) (hn : wordNum u = wordNum v) : u = v := by
  obtain ⟨a,rfl⟩ := exists_parityWord u
  obtain ⟨b,rfl⟩ := exists_parityWord v
  rcases le_total a b with hab | hba
  · exact parityWord_num_ordered hab hc hn
  · exact (parityWord_num_ordered hba hc.symm hn.symm).symm

def prefixLevel (m h : ℕ) : Finset (BWord m) :=
  univ.filter fun w => wordOnes w = h

def prefixFiber (m h D x : ℕ) : Finset (BWord m) :=
  (prefixLevel m h).filter fun w => wordNum w % D = x

theorem prefixLevel_sum (m : ℕ) (f : BWord m → ℕ) :
    (∑ h ∈ range (m+1), ∑ w ∈ prefixLevel m h, f w) = ∑ w : BWord m, f w := by
  simp only [prefixLevel, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro w _
  have hw : wordOnes w ∈ range (m+1) := mem_range.mpr (Nat.lt_succ_of_le (wordOnes_le w))
  simp [hw]

theorem prefixLevel_inj (m h : ℕ) :
    Set.InjOn (@wordNum m) ↑(prefixLevel m h) := by
  intro u hu v hv he
  exact wordNum_injective ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm) he

/-- Sum over every possible prefix count at once. The moment charge
and the diagonal charge each occur just once. -/
theorem prefixFiber_joint (m D : ℕ) (hD : 0 < D) (hle : D ≤ 2 ^ m) :
    2 * D * (∑ h ∈ range (m+1), ∑ x ∈ range D, (prefixFiber m h D x).card ^ 2) ≤
      (2 + m) * (2 ^ m) ^ 2 := by
  have hc : (∑ h ∈ range (m+1), (prefixLevel m h).card) = 2 ^ m := by
    simpa only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, card_univ, prefixCard] using
      prefixLevel_sum m (fun _ => 1)
  have hs : D * (∑ h ∈ range (m+1), ∑ x ∈ range D, (prefixFiber m h D x).card ^ 2) ≤
      D * 2 ^ m + 2 * ∑ w : BWord m, wordNum w := by
    rw [mul_sum]
    calc
      _ ≤ ∑ h ∈ range (m+1), (D * (prefixLevel m h).card +
          2 * ∑ w ∈ prefixLevel m h, wordNum w) :=
        sum_le_sum (fun h _ => bxm_residue_energy (prefixLevel m h)
          (@wordNum m) D hD (prefixLevel_inj m h))
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, hc, prefixLevel_sum]
  calc
    _ ≤ 2 * (D * 2 ^ m + 2 * ∑ w : BWord m, wordNum w) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left 2 hs
    _ ≤ 2 * (2 ^ m * 2 ^ m + 2 * ∑ w : BWord m, wordNum w) :=
      Nat.mul_le_mul_left 2 (Nat.add_le_add (Nat.mul_le_mul_right _ hle) le_rfl)
    _ = 2 * (2 ^ m) ^ 2 + 4 * (∑ w : BWord m, wordNum w) := by ring
    _ = _ := by rw [wordNum_moment, Nat.add_mul]

/-- The unnormalized prefix energy at fixed count. The inequality includes
all prefixes, even those with arbitrarily large real offsets. -/
theorem prefixFiber_energy (m h D : ℕ) (hD : 0 < D) (hle : D ≤ 2 ^ m) :
    2 * D * (∑ x ∈ range D, (prefixFiber m h D x).card ^ 2) ≤
      (2 + m) * (2 ^ m) ^ 2 := by
  have he := bxm_residue_energy (prefixLevel m h) (@wordNum m) D hD (prefixLevel_inj m h)
  have hc : (prefixLevel m h).card ≤ 2 ^ m := by
    calc
      _ ≤ (univ : Finset (BWord m)).card := card_le_card (subset_univ _)
      _ = _ := by rw [card_univ, prefixCard]
  have hs : (∑ w ∈ prefixLevel m h, wordNum w) ≤ ∑ w : BWord m, wordNum w :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  calc
    _ ≤ 2 * (D * (prefixLevel m h).card + 2 * ∑ w ∈ prefixLevel m h, wordNum w) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left 2 he
    _ ≤ 2 * (2 ^ m * 2 ^ m + 2 * ∑ w : BWord m, wordNum w) :=
      Nat.mul_le_mul_left 2 (Nat.add_le_add (Nat.mul_le_mul hle hc) (Nat.mul_le_mul_left 2 hs))
    _ = 2 * (2 ^ m) ^ 2 + 4 * (∑ w : BWord m, wordNum w) := by ring
    _ = _ := by rw [wordNum_moment, Nat.add_mul]

/-- At the paper split, the upper limit on the final count ensures
that the ternary modulus fits inside the dyadic prefix length. -/
theorem prefix_modulus_le {t h : ℕ} (ht : 54 ≤ t) (hh : 100 * h ≤ 51 * t) :
    3 ^ (h+1) ≤ 2 ^ (9*t/10) := by
  have he : 5 * (h+1) ≤ (9*t/10) * 3 := by omega
  have hc : ((3 : ℕ) ^ (h+1)) ^ 3 ≤ (2 ^ (9*t/10)) ^ 3 := by
    calc
      _ = (3^3) ^ (h+1) := by rw [← pow_mul, ← pow_mul, Nat.mul_comm (h+1)]
      _ ≤ (2^5) ^ (h+1) := Nat.pow_le_pow_left (by decide) _
      _ = 2 ^ (5 * (h+1)) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ ((9*t/10) * 3) := Nat.pow_le_pow_right (by decide) he
      _ = _ := pow_mul _ _ _
  by_contra! hgt
  apply not_lt_of_ge hc
  calc
    _ = ((2 : ℕ) ^ (9*t/10)) ^ 2 * 2 ^ (9*t/10) := pow_succ _ 2
    _ < ((2 : ℕ) ^ (9*t/10)) ^ 2 * 3 ^ (h+1) :=
      Nat.mul_lt_mul_of_pos_left hgt (by positivity)
    _ ≤ ((3 : ℕ) ^ (h+1)) ^ 2 * 3 ^ (h+1) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (le_of_lt hgt) 2)
    _ = _ := (pow_succ _ 2).symm

theorem prefixFiber_energy_split {t h : ℕ} (ht : 54 ≤ t) (hh : 100 * h ≤ 51 * t)
    (h₀ : ℕ) :
    2 * 3 ^ (h+1) * (∑ x ∈ range (3 ^ (h+1)),
      (prefixFiber (9*t/10) h₀ (3 ^ (h+1)) x).card ^ 2) ≤
      (2 + 9*t/10) * (2 ^ (9*t/10)) ^ 2 :=
  prefixFiber_energy _ _ _ (by positivity) (prefix_modulus_le ht hh)

end CollatzRS20
