import CollatzDeltaOne.Positive.Spine.Close

/-!
Match only the lower half of the weight distribution. Complementing the
bits pairs every word with a word of complementary weight. At least one
member of each pair has weight at most ⌊t/2⌋. A stopped exponential moment
bounds the fraction that fail a suffix test by 1/8, leaving at least 3/8.
The strict period bound allows us to spend 1/4 of this mass on the tail.
-/

noncomputable section
namespace CollatzDeltaOne.Positive.TowardOne.Median
open Filter Topology Finset CollatzUniformPrefixBound
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def rank (t : ℕ) : ℕ := t / 2

theorem rank_bound (t : ℕ) : 2 * rank t ≤ t := by
  unfold rank
  omega

def kept (t : ℕ) : Finset (Word t) :=
  univ.filter fun w => Good w ∧ wt w ≤ rank t

theorem kept_congr {t x y : ℕ} (h : x ≡ y [MOD 3^rank t]) :
    mass (kept t) x = mass (kept t) y := by
  unfold mass
  refine sum_congr rfl ?_
  intro w hw
  have hw' : wt w ≤ rank t := (mem_filter.mp hw).2.2
  have hh := (h.of_dvd (pow_dvd_pow (3:ℕ) hw')).mul_left (2^t)
  have he : Legal x w ↔ Legal y w :=
    ⟨fun hx => hh.symm.trans hx, fun hy => hh.trans hy⟩
  simp only [he]

theorem kept_lower (t y : ℕ) : mass (kept t) y ≤ value t y := by
  refine le_trans ?_ (value_lower t y)
  have hs : kept t ⊆ good t := by
    intro w hw
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2.1⟩
  unfold mass
  exact sum_le_sum_of_subset_of_nonneg hs (fun w _ _ => by split <;> positivity)

private def stake {t : ℕ} (w : Word t) : ℝ :=
  (9/4 : ℝ)^wt w / (13/8 : ℝ)^t

private def charge {t : ℕ} (w : Word t) : ℝ :=
  if Good w then stake w else 8

private theorem barrier_charge {t : ℕ} (w : Word t) (h : ¬ 5*wt w ≤ 3*t+15) :
    8 ≤ stake w := by
  unfold stake
  apply (le_div_iff₀ (by positivity : 0 < (13/8 : ℝ)^t)).mpr
  have he : ((8 : ℝ) * (13/8)^t)^5 ≤ ((9/4 : ℝ)^wt w)^5 := by
    calc
      _ = (8 : ℝ)^5 * ((13/8)^5)^t := by
        rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm t 5]
      _ ≤ (9/4 : ℝ)^15 * ((9/4)^3)^t :=
        mul_le_mul (by norm_num)
          (pow_le_pow_left₀ (by positivity) (by norm_num) t) (by positivity) (by positivity)
      _ = (9/4 : ℝ)^(15+3*t) := by rw [← pow_mul, ← pow_add]
      _ ≤ (9/4 : ℝ)^(wt w*5) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      _ = _ := pow_mul _ _ _
  by_contra! hlt
  apply not_lt_of_ge he
  calc
    _ = ((9/4 : ℝ)^wt w)^4 * (9/4)^wt w := pow_succ _ 4
    _ < ((9/4 : ℝ)^wt w)^4 * (8 * (13/8)^t) :=
      mul_lt_mul_of_pos_left hlt (by positivity)
    _ ≤ ((8 : ℝ) * (13/8)^t)^4 * (8 * (13/8)^t) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hlt.le 4) (by positivity)
    _ = _ := (pow_succ _ 4).symm

private theorem step_good {t : ℕ} (w : Word t) (b : Bool) :
    Good (firstBit t (b,w)) ↔ Good w ∧ 5*wt (firstBit t (b,w)) ≤ 3*(t+1)+15 := by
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

private def negWord {t : ℕ} (w : Word t) : Word t := fun i => !(w i)

private theorem negWord_twice {t : ℕ} (w : Word t) : negWord (negWord w) = w := by
  funext i
  simp [negWord]

private theorem negWord_wt {t : ℕ} (w : Word t) : wt (negWord w) + wt w = t := by
  induction t with
  | zero => simp [wt]
  | succ t ih =>
    have hh : Fin.tail (negWord w) = negWord (Fin.tail w) := rfl
    have hb : (negWord w 0).toNat + (w 0).toNat = 1 := by
      unfold negWord
      cases w 0 <;> decide
    simp only [wt, hh]
    have := ih (Fin.tail w)
    omega

/-- At least three eighths of all words pass every suffix test and
have weight at most half the length. -/
theorem median_survival (t : ℕ) : (2 : ℝ)^t * (3/8) ≤ (kept t).card := by
  let ind := fun w : Word t => if Good w ∧ wt w ≤ rank t then (1:ℝ) else 0
  let cost := fun w : Word t => charge w + 8 * ind w
  have hn (w : Word t) : 0 ≤ cost w := by
    unfold cost ind charge stake
    split_ifs <;> positivity
  have h8 (w : Word t) (h : wt w ≤ rank t) : 8 ≤ cost w := by
    by_cases hw : Good w
    · have hp : 0 ≤ stake w := by unfold stake; positivity
      simp only [cost, ind, charge, if_pos hw, if_pos (And.intro hw h)]
      linarith only [hp]
    · norm_num [cost, ind, charge, hw]
  have hpair (w : Word t) : 8 ≤ cost w + cost (negWord w) := by
    by_cases hw : wt w ≤ rank t
    · exact (h8 w hw).trans (le_add_of_nonneg_right (hn _))
    · have hw' : wt (negWord w) ≤ rank t := by
        have := negWord_wt w
        unfold rank at hw ⊢
        omega
      exact (h8 _ hw').trans (le_add_of_nonneg_left (hn _))
  let e : Word t ≃ Word t := ⟨negWord, negWord, negWord_twice, negWord_twice⟩
  have he : (∑ w : Word t, cost (negWord w)) = ∑ w : Word t, cost w :=
    Equiv.sum_comp e cost
  have hm : (∑ _w : Word t, (1 : ℝ)) = 2^t := by
    simpa only [one_pow, show (1 : ℝ)+1 = 2 by norm_num] using weight_moment t 1
  have hg : (∑ w : Word t, ind w) = ((kept t).card : ℝ) := by
    unfold ind
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one] <;> rfl
  have hb : 8 * (2 : ℝ)^t ≤ (∑ w : Word t, cost w) + ∑ w : Word t, cost w := by
    rw [← hm, mul_sum]
    calc
      _ ≤ ∑ w : Word t, (cost w + cost (negWord w)) := by
        refine sum_le_sum ?_
        intro w _
        rw [mul_one]
        exact hpair w
      _ = _ := by rw [sum_add_distrib, he]
  have hc : (∑ w : Word t, cost w) = (∑ w : Word t, charge w) + 8 * (kept t).card := by
    unfold cost
    rw [sum_add_distrib, ← mul_sum, hg]
  linarith only [hb, hc, charge_total t]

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

private theorem kept_total (t : ℕ) :
    (3 : ℝ)^t * (3/8) ≤ ∑ y ∈ range (3^t), mass (kept t) y := by
  unfold mass
  rw [sum_comm]
  calc
    _ = ((2 : ℝ)^t * (3/8)) * (3^t / 2^t) := by field_simp <;> ring
    _ ≤ ((kept t).card : ℝ) * (3^t / 2^t) :=
      mul_le_mul_of_nonneg_right (median_survival t) (by positivity)
    _ = ∑ _w ∈ kept t, (3 : ℝ)^t / 2^t := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum (fun w _ => legal_average w)

theorem kept_high (t : ℕ) (ht : 2 ≤ t) :
    ∃ y : ℕ, y % 3 ≠ 0 ∧ 3/8 ≤ mass (kept t) y := by
  by_contra! h
  have hall (y : ℕ) : mass (kept t) y < 3/8 := by
    by_cases hy : y % 3 = 0
    · refine (mass_nonunit (kept t) hy).trans_lt ?_
      have hp : (2 : ℝ)^2 ≤ 2^t := pow_le_pow_right₀ (by norm_num) ht
      rw [div_lt_div_iff₀ (by positivity : 0 < (2 : ℝ)^t) (by norm_num : (0 : ℝ) < 8)]
      linarith only [hp]
    · exact h y hy
  have hu : (∑ y ∈ range (3^t), mass (kept t) y) < ∑ _y ∈ range (3^t), (3/8 : ℝ) :=
    sum_lt_sum (fun y _ => (hall y).le)
      ⟨0,mem_range.mpr (by positivity : 0 < (3 : ℕ)^t),hall 0⟩
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hu
  exact (not_lt_of_ge (kept_total t)) hu

private theorem payment {K : ℝ} (hK : 0 ≤ K) {t : ℕ} (ht : 0 < t) :
    K / ((t:ℝ)+1)^2 ≤ K / (t:ℝ) - K / ((t+1:ℕ):ℝ) := by
  have hp : (0:ℝ) < t := by exact_mod_cast ht
  rw [Nat.cast_succ]
  calc
    _ ≤ K / ((t:ℝ) * (t+1)) := by
      apply div_le_div_of_nonneg_left hK (by positivity)
      nlinarith
    _ = _ := by field_simp <;> ring

/-- Keep the actual starting mass and subtract the tail only once. -/
private theorem retain {T : ℕ} {K : ℝ} (hp : 0 < T) (hK : 0 ≤ K)
    (hs : ∀ t ≥ T, ∀ y : ℕ, value t y ≤ value (t+1) y + K / ((t:ℝ)+1)^2)
    (y t : ℕ) (ht : T ≤ t) :
    value T y - K / (T:ℝ) ≤ value t y := by
  have h : value T y - K / (T:ℝ) ≤ value t y - K / (t:ℝ) := by
    induction t, ht using Nat.le_induction with
    | base => exact le_rfl
    | succ t h ih => linarith only [ih, hs t h y, payment hK (hp.trans_le h)]
  exact h.trans (sub_le_self _ (div_nonneg hK (Nat.cast_nonneg _)))

/-- A single finite test at any chosen power of two. -/
private theorem test {T : ℕ} {K : ℝ} (hp : 0 < T) (hK : 0 ≤ K)
    (hs : ∀ t ≥ T, ∀ y : ℕ, value t y ≤ value (t+1) y + K / ((t:ℝ)+1)^2)
    {A : ℝ} (ha : Tendsto Inverse.mass atTop (𝓝 A)) (k : ℕ) :
    (value T (4*2^k) - K / (T:ℝ)) / (2:ℝ)^k ≤ 4*A := by
  apply Inverse.lower_of_frequent ha
  intro ε he
  refine frequently_atTop.2 ?_
  intro N
  let t := T + N
  refine ⟨k+t, (Nat.le_add_left N T).trans (Nat.le_add_left t k), ?_⟩
  refine (sub_le_self _ he.le).trans ?_
  rw [div_le_iff₀ (by positivity : 0 < (2:ℝ)^k), mul_comm (Inverse.weight _)]
  exact (retain hp hK hs (4*2^k) t (Nat.le_add_right _ _)).trans
    ((value_upper _ _).trans (mass_le_weight _ k))

private theorem period_gain {k p : ℕ} (hk : k < p) :
    4 * (1 / (16 * (2:ℝ)^p)) ≤ (1/8) / (2:ℝ)^k := by
  have hh : (2:ℝ)^(k+1) ≤ 2^p := pow_le_pow_right₀ (by norm_num) hk
  rw [pow_succ] at hh
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hh]

theorem close_at_rank {T : ℕ} {K : ℝ} (ht : 2 ≤ T) (hK : 0 ≤ K)
    (hk : K / (T:ℝ) ≤ 1/4)
    (hs : ∀ t ≥ T, ∀ y : ℕ, value t y ≤ value (t+1) y + K / ((t:ℝ)+1)^2) :
    ∃ δ : ℝ, floorAt (rank T) ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨y,hy,hi⟩ := kept_high T ht
  obtain ⟨k,hp,he⟩ := reach_bounded hy (rank T)
  have hv : 3/8 ≤ value T (4*2^k) := by
    apply le_trans _ (kept_lower T (4*2^k))
    rw [kept_congr (t := T) he]
    exact hi
  obtain ⟨A,ha,_,hu,hl⟩ := density_limit
  refine ⟨A / drift, div_le_div_of_nonneg_right ?_ drift_pos.le, hu, hl⟩
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 4)
  refine (period_gain hp).trans (le_trans ?_ (test (T := T) (by omega) hK hs ha k))
  exact div_le_div_of_nonneg_right (by linarith only [hv,hk]) (by positivity)

end CollatzDeltaOne.Positive.TowardOne.Median
end
