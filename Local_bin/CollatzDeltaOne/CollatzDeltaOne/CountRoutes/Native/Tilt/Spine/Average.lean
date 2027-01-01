import CollatzDeltaOne.CountRoutes.Native.Tilt.Spine.Precision

/-!
Average the stride-34 samples over a complete initial period. The moment
bound pays for a change of representatives in either direction at early
times. From a maximum of the sample sum onwards the fourth-power costs
telescope. The initial interval count follows Weighted.Density.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Refined.CountRoutesTilt
open CollatzDeltaOne.Positive.Effective
open Finset Filter Topology CollatzUniformPrefixBound
open scoped Classical Real
set_option autoImplicit false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4000

private theorem legal_upper {m T : ℕ} (hm : m ≤ T) (w : Word m) :
    (∑ y ∈ range (3^T), if Legal y w then (3:ℝ)^wt w / 2^m else 0) ≤
      (3:ℝ)^T / 2^m := by
  let S := (range (3^T)).filter fun y => Legal y w
  let f (y : ℕ) := y / 3^wt w
  have hw : wt w ≤ T := (wt_le w).trans hm
  have hi : Set.InjOn f (↑S : Set ℕ) := by
    intro x hx y hy he
    change x / 3^wt w = y / 3^wt w at he
    have hu : 2^m*x ≡ offset w [MOD 3^wt w] := (mem_filter.mp (show x ∈ S from hx)).2
    have hv : 2^m*y ≡ offset w [MOD 3^wt w] := (mem_filter.mp (show y ∈ S from hy)).2
    have hc : Nat.Coprime (3^wt w) (2^m) :=
      ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
    have hr : x % 3^wt w = y % 3^wt w :=
      Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one (hu.trans hv.symm)
    calc
      _ = x % 3^wt w + 3^wt w * (x / 3^wt w) := (Nat.mod_add_div _ _).symm
      _ = y % 3^wt w + 3^wt w * (y / 3^wt w) := by rw [he, hr]
      _ = _ := Nat.mod_add_div _ _
  have hs : S.image f ⊆ range (3^(T-wt w)) := by
    intro q hq
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
    apply mem_range.mpr
    unfold f
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hw]
    exact mem_range.mp (mem_filter.mp hy).1
  have hcard := card_le_card hs
  rw [card_image_of_injOn hi, card_range] at hcard
  have hc : (S.card:ℝ) ≤ (3:ℝ)^(T-wt w) := by exact_mod_cast hcard
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  calc
    _ ≤ (3:ℝ)^(T-wt w) * (3^wt w / 2^m) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [← mul_div_assoc, ← pow_add, Nat.sub_add_cancel hw]

private theorem mass_upper {m T : ℕ} (hm : m ≤ T) :
    (∑ y ∈ range (3^T), mass (good m) y) ≤ (3:ℝ)^T := by
  have hc : (good m).card ≤ 2^m := by
    refine (card_le_card (subset_univ (good m))).trans_eq ?_
    simp [Word, Fintype.card_fun]
  have hc' : ((good m).card:ℝ) ≤ 2^m := by exact_mod_cast hc
  unfold mass
  rw [sum_comm]
  calc
    _ ≤ ∑ _w ∈ good m, (3:ℝ)^T / 2^m := sum_le_sum (fun w _ => legal_upper hm w)
    _ = ((good m).card:ℝ) * (3^T / 2^m) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (2:ℝ)^m * (3^T / 2^m) := mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = _ := by field_simp

private theorem telescope {x : ℝ} (hx : 0 < x) :
    1 / (x+1)^4 ≤ 1 / (3*x^3) - 1 / (3*(x+1)^3) := by
  field_simp
  nlinarith only [hx, sq_nonneg x, show 0 ≤ x^3 by positivity]

private def tailPrice (t : ℕ) : ℝ := K / (3*(t:ℝ)^3)

private theorem tail_nonneg (t : ℕ) : 0 ≤ tailPrice t :=
  div_nonneg K_nonneg (by positivity)

private theorem pay_tail {t : ℕ} (ht : chainStart ≤ t) :
    K / ((t:ℝ)+1)^4 ≤ tailPrice t - tailPrice (t+1) := by
  have ht' : 0 < t := (by decide : 0 < chainStart).trans_le ht
  have h := mul_le_mul_of_nonneg_left (telescope (Nat.cast_pos.mpr ht')) K_nonneg
  unfold tailPrice
  rw [Nat.cast_succ]
  simpa only [mul_sub, ← mul_div_assoc, mul_one] using h

private theorem reserve {t : ℕ} (ht : chainStart ≤ t) :
    tailPrice t ≤ 227352356/1000000000 := by
  have hp : (0:ℝ) < chainStart := Nat.cast_pos.mpr (by decide)
  unfold tailPrice
  refine (div_le_div_of_nonneg_left K_nonneg
    (by positivity : (0:ℝ) < 3*(chainStart:ℝ)^3) ?_).trans reserve_bound
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le (Nat.cast_le.mpr ht) 3)
    (by norm_num)

private def sampleSum (T : ℕ) (z : ℕ → ℕ) (t : ℕ) : ℝ :=
  ∑ y ∈ range (3^T), Weighted.sample 34 t (z y)

private def massSum (T : ℕ) (z : ℕ → ℕ) (t : ℕ) : ℝ :=
  ∑ y ∈ range (3^T), mass (good t) (z y)

private theorem dominates (T : ℕ) (z : ℕ → ℕ) (t : ℕ) :
    massSum T z t ≤ sampleSum T z t :=
  sum_le_sum fun y _ => Weighted.sample_lower 34 _ _

private theorem average_rate (T : ℕ) (z : ℕ → ℕ) {t : ℕ} (ht : chainStart ≤ t) :
    sampleSum T z t ≤ sampleSum T z (t+1) +
      K / ((t:ℝ)+1)^4 * (massSum T z (t-t/34) + (3:ℝ)^T) := by
  have hs := sum_le_sum (s := range (3^T)) (fun y _ => weighted_rate t (z y) ht)
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const, card_range,
    nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat] at hs
  exact hs

open CollatzDeltaOne.Positive.Windows.Weighted in
private theorem retained {T R : ℕ} (hT : chainStart ≤ T)
    (hb : 1000 * (2:ℝ)^(3*T/5+3) * (5/4)^T ≤ 3^R)
    {z : ℕ → ℕ} (hz : ∀ y, z y ≡ y [MOD 3^R])
    {n : ℕ} (hn : T ≤ n) : (3:ℝ)^T * (4406793/100000000) ≤ sampleSum T z n := by
  have hid : ∀ y : ℕ, y ≡ y [MOD 3^R] := fun _ => Nat.ModEq.rfl
  have hX : 0 ≤ (3:ℝ)^T := by positivity
  have hv : (3:ℝ)^T * (499/1000) ≤ sampleSum T z T := by
    refine le_trans ?_ (dominates T z T)
    have h := early_shift (m := T) le_rfl hb (z := fun y => y) hid hz
    unfold massSum
    linarith only [mass_total T, h]
  obtain ⟨r, hr, hmax⟩ := exists_max_image (Icc T n) (sampleSum T z)
    ⟨T, mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  obtain ⟨hr₁, hr₂⟩ := mem_Icc.mp hr
  let S := sampleSum T z r
  have hs : (3:ℝ)^T * (499/1000) ≤ S := hv.trans (hmax T (mem_Icc.mpr ⟨le_rfl, hn⟩))
  have hs0 : 0 ≤ S := (show (0:ℝ) ≤ 3^T * (499/1000) by positivity).trans hs
  have hm (m : ℕ) (h : m ≤ n) :
      massSum T z m + (3:ℝ)^T ≤ (2001/499)*S := by
    by_cases h' : m ≤ T
    · have hshift := early_shift h' hb hz (x := fun y => y) hid
      unfold massSum
      linarith only [hshift, mass_upper h', hs, hX]
    · have hlate : massSum T z m ≤ S :=
        (dominates T z m).trans (hmax m (mem_Icc.mpr ⟨le_of_not_ge h', h⟩))
      linarith only [hlate, hs, hX]
  have h4 : 0 ≤ (2001/499)*S := mul_nonneg (by norm_num) hs0
  have step (t : ℕ) (h₁ : r ≤ t) (h₂ : t ≤ n) :
      sampleSum T z t ≤ sampleSum T z (t+1) +
        (tailPrice t - tailPrice (t+1))*((2001/499)*S) := by
    have ht := hT.trans (hr₁.trans h₁)
    refine (average_rate T z ht).trans (add_le_add le_rfl ?_)
    have ha := hm (t-t/34) ((Nat.sub_le _ _).trans h₂)
    have hk : 0 ≤ K / ((t:ℝ)+1)^4 := div_nonneg K_nonneg (by positivity)
    exact (mul_le_mul_of_nonneg_left ha hk).trans
      (mul_le_mul_of_nonneg_right (pay_tail ht) h4)
  have hp (t : ℕ) (ht : r ≤ t) (ht' : t ≤ n) :
      S - tailPrice r * ((2001/499)*S) ≤
        sampleSum T z t - tailPrice t * ((2001/499)*S) := by
    induction t, ht using Nat.le_induction with
    | base => exact le_rfl
    | succ t h ih =>
      have htn := (Nat.le_succ t).trans ht'
      linarith only [ih htn, step t h htn]
  have hl := (hp n hr₂ le_rfl).trans (sub_le_self _ (mul_nonneg (tail_nonneg n) h4))
  have hkr := mul_le_mul_of_nonneg_right (reserve (hT.trans hr₁)) h4
  linarith only [hs, hl, hkr, hX]

open CollatzDeltaOne.Positive.Windows.Weighted in
private theorem high_on_at {T R : ℕ} (hT : chainStart ≤ T)
    (hb : 1000 * (2:ℝ)^(3*T/5+3) * (5/4)^T ≤ 3^R)
    {P : ℕ → Prop}
    (cover : ∀ y : ℕ, y % 3 ≠ 0 → ∃ z, z ≡ y [MOD 3^R] ∧ P z)
    {n : ℕ} (hn : T ≤ n) :
    ∃ z, P z ∧ (4406793/100000000:ℝ) ≤ Weighted.sample 34 n z := by
  have hex (y : ℕ) : ∃ z : ℕ, z ≡ y [MOD 3^R] ∧ (z % 3 = 0 ∨ P z) := by
    by_cases hy : y % 3 = 0
    · exact ⟨y, Nat.ModEq.rfl, Or.inl hy⟩
    obtain ⟨z,he,hp⟩ := cover y hy
    exact ⟨z,he,Or.inr hp⟩
  choose z hz hu using hex
  have hs := retained hT hb hz hn
  by_contra! h
  have hall (y : ℕ) : Weighted.sample 34 n (z y) < 4406793/100000000 := by
    rcases hu y with hy | hpz
    · refine (Weighted.sample_upper 34 _ _).trans_lt ((mass_nonunit _ hy).trans_lt ?_)
      have hn' : 5 ≤ n := (by decide : 5 ≤ chainStart).trans (hT.trans hn)
      have hp : (2:ℝ)^5 ≤ 2^n := pow_le_pow_right₀ (by norm_num) hn'
      rw [div_lt_div_iff₀ (by positivity : 0 < (2:ℝ)^n) (by norm_num : (0:ℝ) < 100000000)]
      linarith only [hp]
    · exact (h (z y) hpz).trans_eq (by norm_num)
  have ht : sampleSum T z n < ∑ _y ∈ range (3^T), (4406793/100000000:ℝ) :=
    sum_lt_sum (fun y _ => (hall y).le)
      ⟨0,mem_range.mpr (by positivity : 0 < (3:ℕ)^T),hall 0⟩
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at ht
  exact (not_lt_of_ge hs) ht

/-- A representative of a unit class retains a sample of at least 4406793/100000000. -/
theorem high_on {P : ℕ → Prop}
    (cover : ∀ y : ℕ, y % 3 ≠ 0 → ∃ z, z ≡ y [MOD 3^precision] ∧ P z)
    {n : ℕ} (hn : chainStart ≤ n) :
    ∃ z, P z ∧ (4406793/100000000:ℝ) ≤ Weighted.sample 34 n z :=
  high_on_at (T := chainStart) (R := precision) le_rfl precision_bound cover hn

end CollatzDeltaOne.Positive.Windows.Refined.CountRoutesTilt
end
