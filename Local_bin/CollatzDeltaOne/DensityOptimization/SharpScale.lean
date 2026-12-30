import CollatzDeltaOne.Positive.Spine.EffectiveScale

/-!
Direct cutoff for the order-twelve coefficient estimate.
The only large comparison at the initial index is split into blocks of 49.
For subsequent indices Bernoulli's inequality controls the growth ratio.
-/

noncomputable section
namespace CollatzDeltaOne.Positive.Sharp
open CollatzUniformPrefixBound
open ConditionalClosure.Reciprocal20
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1100

def level : ℕ := 2^246592
def epsilon : ℝ := 1 / 2^75

private def window (m : ℕ) : ℝ := 13 * ((m:ℝ) + 1) + 1

/-- 11402 = 34 + 49·232 and 246592 = 754 + 1059·232 + 150. -/
private theorem binary_base :
    570200 * window 246592 ^ 11402 * 2^150 ≤ (2:ℝ)^246592 := by
  have hw : window 246592 = 3205710 := by norm_num [window]
  have h₁ : window 246592 ^ 49 ≤ (2:ℝ)^1059 := by rw [hw]; norm_num
  have h₂ : 570200 * window 246592 ^ 34 ≤ (2:ℝ)^754 := by rw [hw]; norm_num
  have hx : 0 ≤ window 246592 := by rw [hw]; positivity
  calc
    _ = (570200 * window 246592 ^ 34) * (window 246592 ^ 49)^232 * 2^150 := by
      rw [mul_assoc (570200:ℝ) (window 246592 ^ 34), ← pow_mul, ← pow_add]
    _ ≤ (2:ℝ)^754 * ((2:ℝ)^1059)^232 * 2^150 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul h₂ (pow_le_pow_left₀ (pow_nonneg hx 49) h₁ 232)
          (pow_nonneg (pow_nonneg hx 49) 232) (by positivity)) (by positivity)
    _ = (2:ℝ)^246592 := by rw [← pow_mul, ← pow_add, ← pow_add]

private theorem window_step {m : ℕ} (hm : 246592 ≤ m) :
    window (m+1) ^ 11402 ≤ 2 * window m ^ 11402 := by
  let y := window (m+1)
  have hy : 296452 ≤ y := by
    have hc : (246592:ℝ) ≤ m := by exact_mod_cast hm
    unfold y window
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [hc]
  have hp : 0 < y := lt_of_lt_of_le (by norm_num) hy
  have hdec : -2 ≤ -(13 / y) := by
    apply neg_le_neg
    exact (div_le_iff₀ hp).mpr (by linarith only [hy])
  have hhalf : (1:ℝ)/2 ≤ 1 + ((11402:ℕ):ℝ) * (-(13 / y)) := by
    rw [Nat.cast_ofNat]
    field_simp
    linarith only [hy]
  have hh := hhalf.trans (one_add_mul_le_pow hdec 11402)
  have he : 1 + -(13 / y) = window m / y := by
    rw [← sub_eq_add_neg]
    apply (eq_div_iff hp.ne').mpr
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hp.ne']
    unfold y window
    rw [Nat.cast_add, Nat.cast_one]
    ring
  rw [he, div_pow, div_le_div_iff₀ (by norm_num) (pow_pos hp _), one_mul,
    mul_comm _ (2:ℝ)] at hh
  exact hh

private theorem binary_bound (m : ℕ) (hm : 246592 ≤ m) :
    570200 * window m ^ 11402 * 2^150 ≤ (2:ℝ)^m := by
  induction m, hm using Nat.le_induction with
  | base => exact binary_base
  | succ m hm ih =>
    calc
      _ ≤ 570200 * (2 * window m ^ 11402) * 2^150 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (window_step hm) (by norm_num)) (by positivity)
      _ = 570200 * window m ^ 11402 * 2^150 * 2 := by ac_rfl
      _ ≤ (2:ℝ)^m * 2 := mul_le_mul_of_nonneg_right ih (by norm_num)
      _ = (2:ℝ)^(m+1) := (pow_succ _ _).symm

private theorem log_bound (m : ℕ) (hm : 246592 ≤ m) :
    100 * (m+1) ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base =>
    exact le_trans (by norm_num : 100 * (246592+1) ≤ (2:ℕ)^25)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 25 ≤ 246592))
  | succ m _ ih =>
    rw [pow_succ]
    omega

private theorem length_bound (r : ℕ) (hr : level ≤ r) :
    2^110 ≤ r / 570200 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 570200)).mpr
  calc
    _ ≤ (2:ℕ)^130 := by norm_num
    _ ≤ level := Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 130 ≤ 246592)
    _ ≤ r := hr

private theorem geometric_term {r L : ℕ} (hL : 2^110 ≤ L)
    (hl : (r:ℝ)+1 ≤ 570200*((L:ℝ)+1)) :
    ((r:ℝ)+1)*(3/2)*(121/128:ℝ)^L ≤ epsilon := by
  have hm := (Effective.geom_bound 2 (by norm_num : (0:ℝ) < 121/128)
    (by norm_num)).2 L
  have hc : 570200*(3/2)*Effective.geom 2 (121/128) ≤ epsilon * 2^110 := by
    norm_num [epsilon, Effective.geom, expConstant, Nat.factorial]
  have hL' : (2:ℝ)^110 ≤ (L:ℝ)+1 :=
    le_trans (by exact_mod_cast hL : (2:ℝ)^110 ≤ (L:ℝ)) (le_add_of_nonneg_right zero_le_one)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (L:ℝ)+1)
  calc
    _ ≤ 570200*((L:ℝ)+1)*(3/2)*(121/128:ℝ)^L*((L:ℝ)+1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hl (by norm_num)) (by positivity)) (by positivity)
    _ = 570200*(3/2)*(((L:ℝ)+1)^2*(121/128:ℝ)^L) := by ring
    _ ≤ 570200*(3/2)*Effective.geom 2 (121/128) :=
      mul_le_mul_of_nonneg_left hm (by norm_num)
    _ ≤ epsilon * 2^110 := hc
    _ ≤ epsilon * ((L:ℝ)+1) := mul_le_mul_of_nonneg_left hL' (by unfold epsilon; positivity)

private theorem forced_term {r L : ℕ} (hr : 0 < r) (hm : 246592 ≤ Nat.log 2 r)
    (hl : (r:ℝ)+1 ≤ 570200*((L:ℝ)+1)) :
    window (Nat.log 2 r) ^ 5701 / Real.sqrt ((L:ℝ)+1) ≤ epsilon := by
  let m := Nat.log 2 r
  have ep : 0 < epsilon := by unfold epsilon; positivity
  have hp : (2:ℝ)^m ≤ (r:ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hr.ne'
  have hb : 570200 * window m ^ 11402 ≤ epsilon^2 * (r:ℝ) := by
    rw [epsilon, div_pow, one_pow, ← pow_mul, one_div, inv_mul_eq_div,
      le_div_iff₀ (by positivity)]
    exact (binary_bound m hm).trans hp
  rw [div_le_iff₀ (by positivity)]
  have hs : (window m ^ 5701)^2 ≤ (epsilon * Real.sqrt ((L:ℝ)+1))^2 := by
    rw [← pow_mul, mul_pow epsilon, Real.sq_sqrt (by positivity)]
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 570200)
    calc
      _ ≤ epsilon^2 * (r:ℝ) := hb
      _ ≤ epsilon^2 * (570200*((L:ℝ)+1)) :=
        mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans hl)
          (by positivity)
      _ = _ := mul_left_comm _ _ _
  exact le_of_sq_le_sq hs (by positivity)

theorem cutoff_bound : ∀ r : ℕ, level ≤ r →
    1000 ≤ r ∧ 100*(Nat.log 2 r+1) ≤ r ∧ 1 ≤ r/(100*(5701+1)) ∧
    CollatzUniformPrefixBound.cost 5701 r ≤ 2 * (5701+1:ℝ) * epsilon := by
  intro r hr
  let L := r / 570200
  have hL : 2^110 ≤ L := length_bound r hr
  have h1000 : 1000 ≤ r :=
    le_trans (by norm_num : 1000 ≤ (2:ℕ)^10)
      ((Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 10 ≤ 246592)).trans hr)
  have hp : 0 < r := (by decide : 0 < 1000).trans_le h1000
  have hm : 246592 ≤ Nat.log 2 r := Nat.le_log_of_pow_le (by decide : 1 < 2) hr
  have hg := (log_bound _ hm).trans (Nat.pow_log_le_self 2 hp.ne')
  have hl : (r:ℝ)+1 ≤ 570200*((L:ℝ)+1) := by
    have hu : r < (L+1)*570200 :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 570200)).mp (Nat.lt_succ_self L)
    rw [Nat.mul_comm] at hu
    exact_mod_cast Nat.succ_le_of_lt hu
  refine ⟨h1000, hg, le_trans (by norm_num : 1 ≤ (2:ℕ)^110) hL, ?_⟩
  have ha := geometric_term hL hl
  have hb := forced_term hp hm hl
  change (((5701+1:ℕ):ℝ)) * (((r:ℝ)+1)*(3/2)*(121/128:ℝ)^L +
    (13*((Nat.log 2 r+1:ℕ):ℝ)+1)^5701 / Real.sqrt ((L:ℝ)+1)) ≤ _
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_left (add_le_add ha hb)
    (by norm_num : (0:ℝ) ≤ 5701+1)).trans ?_
  exact le_of_eq (by ring)

#print axioms cutoff_bound

end CollatzDeltaOne.Positive.Sharp
end
