import CollatzUniformPrefixBound.Spine.Words

/-!
The forward parity word gives a bijection from a full period to
words paired with the starting class modulo three. We count each
of these three classes separately, then sum by odd count.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

noncomputable section
namespace CollatzUniformPrefixBound
open Finset CollatzAP
open ConditionalClosure.Reciprocal20
open ConditionalClosure.Reciprocal20.Periods
open scoped Classical

def parityWord (t n : ℕ) : Word t :=
  fun i => decide (orbit i.val n % 2 ≠ 0)

private theorem parityWord_tail (t n : ℕ) :
    Fin.tail (parityWord (t+1) n) = parityWord t (H n) := by
  funext i
  change decide (orbit (i.val+1) n % 2 ≠ 0) = decide (orbit i.val (H n) % 2 ≠ 0)
  rw [orbit_succ_first]

private theorem parityWord_head (t n : ℕ) :
    (parityWord (t+1) n 0).toNat = if n % 2 = 0 then 0 else 1 := by
  change (decide (n % 2 ≠ 0)).toNat = _
  by_cases hn : n % 2 = 0 <;> simp [hn]

theorem parityWord_wt (t n : ℕ) : wt (parityWord t n) = recordOdds t n := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih =>
    rw [wt, parityWord_tail, parityWord_head, ih, recordOdds]

theorem parityWord_affine (t n : ℕ) :
    2^t * orbit t n = 3 ^ wt (parityWord t n) * n + offset (parityWord t n) := by
  induction t generalizing n with
  | zero => simp [wt, offset]
  | succ t ih =>
    rw [orbit_succ_first, wt, offset, parityWord_tail, parityWord_head]
    rw [show (2 : ℕ)^(t+1) * orbit t (H n) = 2 * (2^t * orbit t (H n)) by
      rw [pow_succ]; ring, ih]
    by_cases hn : n % 2 = 0
    · have hH : 2 * H n = n := by rw [H, if_pos hn]; omega
      rw [if_pos hn, Nat.add_zero]
      calc
        _ = 3 ^ wt (parityWord t (H n)) * (2 * H n) +
            2 * offset (parityWord t (H n)) := by ring
        _ = _ := by rw [hH] <;> ring
    · have hH : 2 * H n = 3*n+1 := by rw [H, if_neg hn]; omega
      rw [if_neg hn, pow_succ]
      calc
        _ = 3 ^ wt (parityWord t (H n)) * (2 * H n) +
            2 * offset (parityWord t (H n)) := by ring
        _ = _ := by rw [hH] <;> ring

private theorem parityWord_mod {t a b : ℕ} (he : parityWord t a = parityWord t b) :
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

private def code (t i : ℕ) : Word t × ℕ := (parityWord t (i+1), (i+1) % 3)

private theorem code_inj (t : ℕ) : Set.InjOn (code t) ↑(range (period t)) := by
  intro i hi j hj he
  have hw : parityWord t (i+1) = parityWord t (j+1) := congrArg Prod.fst he
  have hr : i+1 ≡ j+1 [MOD 3] := by
    change (i+1) % 3 = (j+1) % 3
    exact congrArg Prod.snd he
  have hc : Nat.Coprime 3 (2^t) := (show Nat.Coprime 3 2 by decide).pow_right _
  have hp : i+1 ≡ j+1 [MOD period t] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hr, parityWord_mod hw⟩
  exact (Nat.ModEq.add_right_cancel' 1 hp).eq_of_lt_of_lt
    (mem_range.mp hi) (mem_range.mp hj)

private theorem code_image (t : ℕ) :
    (range (period t)).image (code t) = (univ : Finset (Word t)) ×ˢ range 3 := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_univ _, mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 3))⟩
  · rw [card_image_of_injOn (code_inj t), card_range, card_product, card_range, card_univ]
    simp only [Word, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, period]
    exact le_of_eq (Nat.mul_comm _ _)

private theorem code_surj {t r : ℕ} (w : Word t) (hr : r < 3) :
    ∃ i ∈ range (period t), parityWord t (i+1) = w ∧ (i+1) % 3 = r := by
  have hm : (w,r) ∈ (range (period t)).image (code t) := by
    rw [code_image]
    exact mem_product.mpr ⟨mem_univ _, mem_range.mpr hr⟩
  obtain ⟨i,hi,he⟩ := mem_image.mp hm
  exact ⟨i, hi, congrArg Prod.fst he, congrArg Prod.snd he⟩

private theorem stride_eq (h : ℕ) : stride h = 3^(h+1) := by
  rw [stride, pow_succ, Nat.mul_comm]

private theorem scaled_inj {t h a b : ℕ} (ha : a < stride h) (hb : b < stride h)
    (he : (2 : Res h)^t * (a : Res h) = (2 : Res h)^t * (b : Res h)) : a = b := by
  have he' : ((2^t * a : ℕ) : Res h) = ((2^t * b : ℕ) : Res h) := by
    push_cast
    exact he
  have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mp he'
  have hc : Nat.Coprime (3^(h+1)) (2^t) :=
    ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
  rw [stride_eq] at ha hb
  exact (Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one hm).eq_of_lt_of_lt ha hb

private def residue (t h v r : ℕ) : Res h :=
  (2 : Res h)^t * v - (3 : Res h)^h * r

private theorem scaled_tag {t n h r : ℕ} (ho : recordOdds t n = h)
    (hr : n % 3 = r) :
    (offset (parityWord t n) : Res h) = residue t h (tag t n) r := by
  have hl : (3 : Res h)^h * (n : Res h) = (3 : Res h)^h * (r : Res h) := by
    have hu : n ≡ r [MOD 3] := by rw [← hr]; exact (Nat.mod_modEq n 3).symm
    have hm := hu.mul_left' (3^h)
    rw [← pow_succ] at hm
    have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm
    push_cast at he
    exact he
  have ha := parityWord_affine t n
  rw [parityWord_wt, ho] at ha
  have he : ((2^t * orbit t n : ℕ) : Res h) =
      ((3^h * n + offset (parityWord t n) : ℕ) : Res h) :=
    congrArg (fun x : ℕ => (x : Res h)) ha
  push_cast at he
  rw [hl] at he
  unfold residue tag
  rw [ho, stride_eq, ZMod.natCast_mod]
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans he.symm)

private def countClass (t h v r : ℕ) : ℕ :=
  (((range (period t)).filter fun i => entry t i = (h,v)).filter
    fun i => (i+1) % 3 = r).card

private theorem tag_lt (t n : ℕ) : tag t n < stride (recordOdds t n) :=
  Nat.mod_lt _ (by unfold stride; positivity)

private theorem countClass_eq {t h v r : ℕ} (hv : v < stride h) (hr : r < 3) :
    countClass t h v r = freq t h (residue t h v r) := by
  unfold countClass freq
  refine card_bij (fun i _ => parityWord t (i+1)) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi, hri⟩ := mem_filter.mp hi
    have hu := (mem_filter.mp hi).2
    have ho : recordOdds t (i+1) = h := congrArg Prod.fst hu
    have ht : tag t (i+1) = v := congrArg Prod.snd hu
    refine mem_filter.mpr ⟨mem_univ _, (parityWord_wt _ _).trans ho, ?_⟩
    rw [scaled_tag ho hri, ht]
  · intro i hi j hj he
    obtain ⟨hi, hri⟩ := mem_filter.mp hi
    obtain ⟨hj, hrj⟩ := mem_filter.mp hj
    exact code_inj t (mem_filter.mp hi).1 (mem_filter.mp hj).1
      (Prod.ext he (hri.trans hrj.symm))
  · intro w hw
    obtain ⟨hwt, hres⟩ := (mem_filter.mp hw).2
    obtain ⟨i,hi,he,hri⟩ := code_surj w hr
    have ho : recordOdds t (i+1) = h :=
      (parityWord_wt _ _).symm.trans ((congrArg wt he).trans hwt)
    have htag := tag_lt t (i+1)
    rw [ho] at htag
    have hs := scaled_tag ho hri
    rw [he, hres] at hs
    have ht : tag t (i+1) = v := by
      unfold residue at hs
      exact scaled_inj (t := t) htag hv (sub_left_inj.mp hs.symm)
    refine ⟨i, mem_filter.mpr ⟨mem_filter.mpr ⟨hi, ?_⟩, hri⟩, he⟩
    exact Prod.ext ho ht

private theorem class_split (t h v : ℕ) :
    fullCount t (h,v) =
      countClass t h v 0 + countClass t h v 1 + countClass t h v 2 := by
  let s := (range (period t)).filter fun i => entry t i = (h,v)
  have he (r : ℕ) : countClass t h v r =
      ∑ i ∈ s, if (i+1) % 3 = r then 1 else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one] <;> rfl
  have hf : fullCount t (h,v) = ∑ _i ∈ s, (1 : ℕ) := by
    rw [sum_const, nsmul_eq_mul, mul_one] <;> rfl
  rw [hf, he 0, he 1, he 2, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  split_ifs <;> omega

/-- Translating the three starting classes to a common base point
makes the signed excess exactly the difference used by the word estimate. -/
theorem signed_excess {t h v : ℕ} (hv : v < stride h) :
    3 * (restrictedCount t (h,v) : ℝ) - (fullCount t (h,v) : ℝ) =
      diff h (fun u => (freq t h u : ℝ)) (residue t h v 2) := by
  have h₀ : residue t h v 0 = residue t h v 2 + 2 * 3^h := by
    unfold residue
    push_cast
    ring
  have h₁ : residue t h v 1 = residue t h v 2 + 3^h := by
    unfold residue
    push_cast
    ring
  change 3 * (countClass t h v 2 : ℝ) - (fullCount t (h,v) : ℝ) = _
  rw [class_split, countClass_eq hv (by decide : 0 < 3),
    countClass_eq hv (by decide : 1 < 3), countClass_eq hv (by decide : 2 < 3), h₀, h₁]
  unfold diff
  push_cast
  ring

private theorem excess_le {t h v : ℕ} (hv : v < stride h) :
    (excess t (h,v) : ℝ) ≤
      |diff h (fun u => (freq t h u : ℝ)) (residue t h v 2)| := by
  rw [← signed_excess hv]
  unfold excess
  rcases le_total (fullCount t (h,v)) (3 * restrictedCount t (h,v)) with he | he
  · rw [Nat.cast_sub he, Nat.cast_mul, Nat.cast_ofNat]
    exact le_abs_self _
  · rw [Nat.sub_eq_zero_of_le he, Nat.cast_zero]
    exact abs_nonneg _

private theorem support_bounds {t : ℕ} {u : ℕ × ℕ} (hu : u ∈ supportAt t) :
    u.1 ≤ t ∧ u.2 < stride u.1 := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  exact ⟨recordOdds_le _ _, tag_lt _ _⟩

private theorem layer_le (t h : ℕ) :
    (∑ u ∈ (supportAt t).filter (fun u => u.1 = h), (excess t u : ℝ)) ≤
      ∑ x : Res h, |diff h (fun z => (freq t h z : ℝ)) x| := by
  let s := (supportAt t).filter (fun u => u.1 = h)
  let f (u : ℕ × ℕ) := residue t h u.2 2
  let g (x : Res h) := |diff h (fun z => (freq t h z : ℝ)) x|
  have hb (u : ℕ × ℕ) (hu : u ∈ s) : u.1 = h ∧ u.2 < stride h := by
    obtain ⟨hs,he⟩ := mem_filter.mp hu
    exact ⟨he, he ▸ (support_bounds hs).2⟩
  have hi : Set.InjOn f ↑s := by
    intro a ha b hb' he
    obtain ⟨ha₁,ha₂⟩ := hb a ha
    obtain ⟨hb₁,hb₂⟩ := hb b hb'
    change residue t h a.2 2 = residue t h b.2 2 at he
    unfold residue at he
    exact Prod.ext (ha₁.trans hb₁.symm)
      (scaled_inj (t := t) ha₂ hb₂ (sub_left_inj.mp he))
  calc
    _ ≤ ∑ u ∈ s, g (f u) := by
      refine sum_le_sum ?_
      rintro ⟨k,v⟩ hu
      obtain ⟨he,hv⟩ := hb (k,v) hu
      change k = h at he
      subst k
      exact excess_le hv
    _ = ∑ x ∈ s.image f, g x := by rw [sum_image hi]
    _ ≤ ∑ x : Res h, g x :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)

theorem discrepancy_le_err (t : ℕ) : (discrepancy t : ℝ) ≤ err t := by
  unfold discrepancy err
  rw [Nat.cast_sum]
  calc
    _ = ∑ h ∈ range (t+1),
        ∑ u ∈ (supportAt t).filter (fun u => u.1 = h), (excess t u : ℝ) := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro u hu
      have hh : u.1 ∈ range (t+1) := mem_range.mpr (Nat.lt_succ_of_le (support_bounds hu).1)
      simp [hh]
    _ ≤ _ := sum_le_sum (fun h _ => layer_le t h)

theorem histogram_of_joint {m : ℕ} (hj : Joint m) : Periods.DyadicHistogram m := by
  obtain ⟨L,_,hL⟩ := hj
  obtain ⟨K,hK⟩ := exists_nat_ge L
  refine ⟨K, ?_⟩
  intro j
  let t : ℕ := 2^j
  have ht : 1 ≤ t := Nat.succ_le_of_lt (by unfold t; positivity)
  have hreal : (t : ℝ)^m * (discrepancy t : ℝ) ≤ (K : ℝ) * (2 : ℝ)^t :=
    calc
      _ ≤ (t : ℝ)^m * err t :=
        mul_le_mul_of_nonneg_left (discrepancy_le_err t) (by positivity)
      _ ≤ L * (2 : ℝ)^t := hL t ht
      _ ≤ _ := mul_le_mul_of_nonneg_right hK (by positivity)
  change t^m * discrepancy t ≤ K * 2^t
  exact_mod_cast hreal

end CollatzUniformPrefixBound
end
