import CollatzDeltaOne.Positive.Spine.Base
import CollatzUniformPrefixBound.Spine.Tails

/-!
Survival at all suffix lengths by a stopped exponential moment.
Prepending a fair bit preserves the mean of the tilt. On first failure
the tilt is at least two, so charging two to every failed word can
only decrease the mean. Averaging over the terminal residue then
gives a unit with legal surviving mass at least one half.
-/

noncomputable section
namespace CollatzDeltaOne.Positive
open Finset CollatzUniformPrefixBound
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

private def stake {t : ℕ} (w : Word t) : ℝ :=
  (3/2 : ℝ)^wt w / (5/4 : ℝ)^t

private def charge {t : ℕ} (w : Word t) : ℝ :=
  if Good w then stake w else 2

private theorem barrier_charge {t : ℕ} (w : Word t) (h : ¬ 5*wt w ≤ 3*t+200) :
    2 ≤ stake w := by
  unfold stake
  apply (le_div_iff₀ (by positivity : 0 < (5/4 : ℝ)^t)).mpr
  have he : ((2 : ℝ) * (5/4)^t)^5 ≤ ((3/2 : ℝ)^wt w)^5 := by
    calc
      _ = (2 : ℝ)^5 * ((5/4)^5)^t := by
        rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm t 5]
      _ ≤ (3/2 : ℝ)^10 * ((3/2)^3)^t :=
        mul_le_mul (by norm_num)
          (pow_le_pow_left₀ (by positivity) (by norm_num) t) (by positivity) (by positivity)
      _ = (3/2 : ℝ)^(10+3*t) := by rw [← pow_mul, ← pow_add]
      _ ≤ (3/2 : ℝ)^(wt w*5) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      _ = _ := pow_mul _ _ _
  by_contra! hlt
  apply not_lt_of_ge he
  calc
    _ = ((3/2 : ℝ)^wt w)^4 * (3/2)^wt w := pow_succ _ 4
    _ < ((3/2 : ℝ)^wt w)^4 * (2 * (5/4)^t) :=
      mul_lt_mul_of_pos_left hlt (by positivity)
    _ ≤ ((2 : ℝ) * (5/4)^t)^4 * (2 * (5/4)^t) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hlt.le 4) (by positivity)
    _ = _ := (pow_succ _ 4).symm

private theorem step_good {t : ℕ} (w : Word t) (b : Bool) :
    Good (firstBit t (b,w)) ↔ Good w ∧ 5*wt (firstBit t (b,w)) ≤ 3*(t+1)+200 := by
  have he : Fin.tail (firstBit t (b,w)) = w :=
    congrArg Prod.snd ((firstBit t).symm_apply_apply (b,w))
  rw [Good, he]

private theorem charge_step {t : ℕ} (w : Word t) :
    charge (firstBit t (false,w)) + charge (firstBit t (true,w)) ≤ 2 * charge w := by
  by_cases hw : Good w
  · have hs (b : Bool) : charge (firstBit t (b,w)) ≤ stake (firstBit t (b,w)) := by
      unfold charge
      by_cases hg : Good (firstBit t (b,w))
      · rw [if_pos hg]
      rw [if_neg hg]
      exact barrier_charge _ (fun h => hg ((step_good w b).mpr ⟨hw,h⟩))
    refine (add_le_add (hs false) (hs true)).trans (le_of_eq ?_)
    rw [charge, if_pos hw]
    simp only [stake, wt_head, Bool.toNat_false, Bool.toNat_true, Nat.add_zero, pow_succ]
    field_simp <;> ring
  · have hs (b : Bool) : ¬ Good (firstBit t (b,w)) :=
      fun h => hw ((step_good w b).mp h).1
    norm_num [charge, hw, hs]

private theorem charge_total (t : ℕ) :
    (∑ w : Word t, charge w) ≤ (2 : ℝ)^t := by
  induction t with
  | zero => simp [charge, Good, stake, wt, Word, Fintype.card_fun]
  | succ t ih =>
    rw [CollatzUniformPrefixBound.sum_cons]
    calc
      _ ≤ ∑ w : Word t, 2 * charge w := sum_le_sum (fun w _ => charge_step w)
      _ = 2 * ∑ w : Word t, charge w := (mul_sum _ _ _).symm
      _ ≤ 2 * (2 : ℝ)^t := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := (pow_succ' _ _).symm

theorem fair_survival (t : ℕ) : (2 : ℝ)^t / 2 ≤ (good t).card := by
  have hm : (∑ _w : Word t, (1 : ℝ)) = 2^t := by
    simpa only [one_pow, show (1 : ℝ)+1 = 2 by norm_num] using weight_moment t 1
  have hg : (∑ w : Word t, if Good w then (1 : ℝ) else 0) = (good t).card := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one] <;> rfl
  have h : 2 * (2 : ℝ)^t ≤ (∑ w : Word t, charge w) + 2 * (good t).card := by
    rw [← hm, ← hg, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum ?_
    intro w _
    by_cases hw : Good w
    · have hp : 0 ≤ stake w := by unfold stake; positivity
      rw [charge, if_pos hw, if_pos hw]
      linarith only [hp]
    · norm_num [charge, hw]
  linarith only [h, charge_total t]

private def output (t y : ℕ) : ℕ := (2^t * y) % 3^t

private theorem output_range (t : ℕ) :
    (range (3^t)).image (output t) = range (3^t) := by
  have hi : Set.InjOn (output t) ↑(range (3^t)) := by
    intro x hx y hy he
    have hc : Nat.Coprime (3^t) (2^t) :=
      ((show Nat.Coprime 3 2 by decide).pow_left t).pow_right t
    have hm : 2^t*x ≡ 2^t*y [MOD 3^t] := he
    exact (Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one hm).eq_of_lt_of_lt
      (mem_range.mp hx) (mem_range.mp hy)
  refine eq_of_subset_of_card_le ?_ (card_image_of_injOn hi).symm.le
  intro z hz
  obtain ⟨y,_,rfl⟩ := mem_image.mp hz
  exact mem_range.mpr (Nat.mod_lt _ (by positivity : 0 < (3 : ℕ)^t))

private theorem legal_count {t : ℕ} (w : Word t) :
    3^(t - wt w) ≤ ((range (3^t)).filter fun y => Legal y w).card := by
  let m := 3^wt w
  let b := offset w % m
  let code := fun i : ℕ => b + m*i
  let S := (range (3^t)).filter fun y => Legal y w
  have hp : 0 < m := by dsimp [m]; positivity
  have hb : b < m := Nat.mod_lt _ hp
  have ht : m * 3^(t - wt w) = 3^t := by
    unfold m
    rw [← pow_add, Nat.add_sub_of_le (wt_le w)]
  have hi : Set.InjOn code ↑(range (3^(t - wt w))) := by
    intro i _ j _ he
    change b + m*i = b + m*j at he
    exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel he)
  have hs : (range (3^(t - wt w))).image code ⊆ S.image (output t) := by
    intro z hz
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hz
    have hlt : code i < 3^t := by
      have hh := Nat.mul_le_mul_left m (show i + 1 ≤ 3^(t - wt w) from mem_range.mp hi')
      rw [Nat.mul_succ,ht] at hh
      dsimp only [code]
      omega
    have hm : code i ∈ (range (3^t)).image (output t) := by
      rw [output_range]
      exact mem_range.mpr hlt
    obtain ⟨y,hy,he⟩ := mem_image.mp hm
    refine mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, ?_⟩, he⟩
    have hc : output t y ≡ 2^t*y [MOD 3^t] := Nat.mod_modEq _ _
    have hd : m ∣ 3^t := ⟨3^(t - wt w), ht.symm⟩
    have hz : output t y ≡ offset w [MOD m] := by
      rw [he]
      change b + m*i ≡ offset w [MOD m]
      rw [Nat.add_modulus_mul_modEq_iff] <;> exact Nat.mod_modEq (offset w) m
    exact (hc.of_dvd hd).symm.trans hz
  calc
    _ = ((range (3^(t - wt w))).image code).card := by
      rw [card_image_of_injOn hi,card_range]
    _ ≤ (S.image (output t)).card := card_le_card hs
    _ ≤ _ := card_image_le

private theorem legal_average {t : ℕ} (w : Word t) :
    (3 : ℝ)^t / 2^t ≤
      ∑ y ∈ range (3^t), if Legal y w then (3 : ℝ)^wt w / 2^t else 0 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hc : (3 : ℝ)^(t-wt w) ≤ (((range (3^t)).filter fun y => Legal y w).card : ℝ) := by
    exact_mod_cast legal_count w
  calc
    _ = (3 : ℝ)^(t-wt w) * (3^wt w / 2^t) := by
      rw [← mul_div_assoc, ← pow_add, Nat.sub_add_cancel (wt_le w)]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

theorem mass_total (t : ℕ) :
    (3 : ℝ)^t * (1/2) ≤ ∑ y ∈ range (3^t), mass (good t) y := by
  unfold mass
  rw [sum_comm]
  calc
    _ = ((2 : ℝ)^t / 2) * (3^t / 2^t) := by field_simp <;> ring
    _ ≤ ((good t).card : ℝ) * (3^t / 2^t) :=
      mul_le_mul_of_nonneg_right (fair_survival t) (by positivity)
    _ = ∑ _w ∈ good t, (3 : ℝ)^t / 2^t := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum (fun w _ => legal_average w)

private theorem offset_class {t : ℕ} (w : Word t) :
    (wt w = 0 ∧ offset w = 0) ∨ (0 < wt w ∧ offset w % 3 ≠ 0) := by
  induction t with
  | zero => simp [wt,offset]
  | succ t ih =>
    obtain ⟨⟨b,v⟩,rfl⟩ := (firstBit t).surjective w
    rw [wt_head, offset_head]
    rcases ih v with ⟨hv,ho⟩ | ⟨hv,ho⟩
    · cases b <;> norm_num [hv,ho]
    · have hp : (3 : ℕ)^wt v % 3 = 0 :=
        Nat.mod_eq_zero_of_dvd (show 3 ∣ 3^wt v by
          simpa using pow_dvd_pow (3 : ℕ) (show 1 ≤ wt v from hv))
      cases b <;> simp only [Bool.toNat_false, Bool.toNat_true, mul_zero, mul_one] <;> omega

private theorem nonunit_word {t y : ℕ} (hy : y % 3 = 0) (w : Word t) (h : Legal y w) :
    wt w = 0 ∧ offset w = 0 := by
  rcases offset_class w with hh | ⟨hp,ho⟩
  · exact hh
  have hd : 3 ∣ 3^wt w := by
    simpa using pow_dvd_pow (3 : ℕ) (show 1 ≤ wt w from hp)
  have hz : 2^t*y ≡ 0 [MOD 3] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hy) _)
  have hc : 2^t*y ≡ offset w [MOD 3^wt w] := h
  have he : offset w ≡ 0 [MOD 3] := (hc.of_dvd hd).symm.trans hz
  exact (ho (Nat.mod_eq_zero_of_dvd (Nat.modEq_zero_iff_dvd.mp he))).elim

theorem mass_nonunit {t y : ℕ} (S : Finset (Word t)) (hy : y % 3 = 0) :
    mass S y ≤ (1 : ℝ) / 2^t := by
  unfold mass
  by_cases h : ∃ w ∈ S, Legal y w
  · obtain ⟨w,hw,hl⟩ := h
    obtain ⟨hw₀,ho₀⟩ := nonunit_word hy w hl
    have hu (v : Word t) (_ : v ∈ S) (hne : v ≠ w) : ¬ Legal y v := by
      intro hv
      obtain ⟨hv₀,ho⟩ := nonunit_word hy v hv
      exact hne (offset_injective v w (hv₀.trans hw₀.symm) (ho.trans ho₀.symm))
    rw [sum_eq_single_of_mem w hw]
    · rw [if_pos hl, hw₀, pow_zero]
    · intro v hv hne
      exact if_neg (hu v hv hne)
  · have hz : (∑ w ∈ S, if Legal y w then (3 : ℝ)^wt w / 2^t else 0) = 0 := by
      refine sum_eq_zero ?_
      intro w hw
      exact if_neg (fun hl => h ⟨w,hw,hl⟩)
    rw [hz]
    positivity

/-- At every length at least two, some unit terminal residue carries
at least half a unit of surviving inverse mass. -/
theorem high (t : ℕ) (ht : 2 ≤ t) :
    ∃ y : ℕ, y % 3 ≠ 0 ∧ 1/2 ≤ mass (good t) y := by
  by_contra! h
  have hall (y : ℕ) : mass (good t) y < 1/2 := by
    by_cases hy : y % 3 = 0
    · refine (mass_nonunit (good t) hy).trans_lt ?_
      have hp : (2 : ℝ)^2 ≤ 2^t := pow_le_pow_right₀ (by norm_num) ht
      rw [div_lt_div_iff₀ (by positivity : 0 < (2 : ℝ)^t) (by norm_num : (0 : ℝ) < 2)]
      linarith only [hp]
    · exact h y hy
  have hu : (∑ y ∈ range (3^t), mass (good t) y) < ∑ _y ∈ range (3^t), (1/2 : ℝ) :=
    sum_lt_sum (fun y _ => (hall y).le)
      ⟨0,mem_range.mpr (by positivity : 0 < (3 : ℕ)^t),hall 0⟩
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hu
  exact (not_lt_of_ge (mass_total t)) hu

end CollatzDeltaOne.Positive
end
