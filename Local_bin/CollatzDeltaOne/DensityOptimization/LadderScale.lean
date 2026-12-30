import CollatzDeltaOne.Positive.SharpPrimitive

/-! Scale conditions for one additional order of coefficient decay. -/
noncomputable section
namespace CollatzDeltaOne.Positive.Sharp.Ladder
open CollatzUniformPrefixBound
open ConditionalClosure.Reciprocal20
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1100

def win (m : ℕ) : ℝ := 13 * ((m:ℝ) + 1) + 1

structure Scale (K U : ℕ) : Prop where
  bound : K ≤ 5701
  large : 130 ≤ U
  start : 2 * (2*K) ≤ U
  base : (570200:ℝ) * win U ^ (2*K) * (2:ℝ)^150 ≤ (2:ℝ)^U

theorem block (d a b c e f u : ℕ) (h : e+f*c+150 ≤ u)
    (h₁ : win u ^ b ≤ (2:ℝ)^f)
    (h₂ : (d:ℝ) * win u ^ a ≤ (2:ℝ)^e) :
    (d:ℝ) * win u ^ (a+b*c) * 2^150 ≤ (2:ℝ)^u := by
  calc
    _ = ((d:ℝ) * win u ^ a) * (win u ^ b)^c * 2^150 := by
      rw [mul_assoc (d:ℝ) (win u ^ a), ← pow_mul, ← pow_add]
    _ ≤ (2:ℝ)^e * ((2:ℝ)^f)^c * 2^150 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul h₂ (pow_le_pow_left₀ (by unfold win; positivity) h₁ c)
          (by unfold win; positivity) (by positivity)) (by positivity)
    _ ≤ (2:ℝ)^u := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) h

variable {K U : ℕ}

private theorem win_step {m : ℕ} (hm : 2*(2*K) ≤ m) :
    win (m+1) ^ (2*K) ≤ 2 * win m ^ (2*K) := by
  let y := win (m+1)
  have hy : 26 * ((2*K : ℕ) : ℝ) ≤ y := by
    have hc : 2 * ((2*K : ℕ):ℝ) ≤ m := by exact_mod_cast hm
    unfold y win
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [hc]
  have hp : 0 < y := by unfold y win; positivity
  have hdec : -2 ≤ -(13 / y) := by
    apply neg_le_neg
    exact (div_le_iff₀ hp).mpr (by unfold y win; linarith [Nat.cast_nonneg (α := ℝ) (m+1)])
  have hhalf : (1:ℝ)/2 ≤ 1 + (((2*K):ℕ):ℝ) * (-(13 / y)) := by
    field_simp
    linarith only [hy]
  have hh := hhalf.trans (one_add_mul_le_pow hdec (2*K))
  have he : 1 + -(13 / y) = win m / y := by
    rw [← sub_eq_add_neg]
    apply (eq_div_iff hp.ne').mpr
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hp.ne']
    unfold y win
    rw [Nat.cast_add, Nat.cast_one]
    ring
  rw [he, div_pow, div_le_div_iff₀ (by norm_num) (pow_pos hp _), one_mul,
    mul_comm _ (2:ℝ)] at hh
  exact hh

private theorem binary_bound (hs : Scale K U) (m : ℕ) (hm : U ≤ m) :
    570200 * win m ^ (2*K) * 2^150 ≤ (2:ℝ)^m := by
  induction m, hm using Nat.le_induction with
  | base => exact hs.base
  | succ m hm ih =>
    calc
      _ ≤ 570200 * (2 * win m ^ (2*K)) * 2^150 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (win_step (K := K) (hs.start.trans hm)) (by norm_num)) (by positivity)
      _ = 570200 * win m ^ (2*K) * 2^150 * 2 := by ac_rfl
      _ ≤ (2:ℝ)^m * 2 := mul_le_mul_of_nonneg_right ih (by norm_num)
      _ = (2:ℝ)^(m+1) := (pow_succ _ _).symm

private theorem log_bound (m : ℕ) (hm : 130 ≤ m) :
    100 * (m+1) ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base =>
    exact le_trans (by norm_num : 100 * (130+1) ≤ (2:ℕ)^25)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 25 ≤ 130))
  | succ m _ ih =>
    rw [pow_succ]
    omega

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

private theorem forced_term (hs : Scale K U) {r L : ℕ} (hr : 0 < r) (hm : U ≤ Nat.log 2 r)
    (hl : (r:ℝ)+1 ≤ 570200*((L:ℝ)+1)) :
    win (Nat.log 2 r) ^ K / Real.sqrt ((L:ℝ)+1) ≤ epsilon := by
  let m := Nat.log 2 r
  have ep : 0 < epsilon := by unfold epsilon; positivity
  have hp : (2:ℝ)^m ≤ (r:ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hr.ne'
  have hb : 570200 * win m ^ (2*K) ≤ epsilon^2 * (r:ℝ) := by
    rw [epsilon, div_pow, one_pow, ← pow_mul, one_div, inv_mul_eq_div,
      le_div_iff₀ (by positivity)]
    exact (binary_bound hs m hm).trans hp
  rw [div_le_iff₀ (by positivity)]
  have hs : (win m ^ K)^2 ≤ (epsilon * Real.sqrt ((L:ℝ)+1))^2 := by
    rw [← pow_mul, Nat.mul_comm K 2, mul_pow epsilon, Real.sq_sqrt (by positivity)]
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 570200)
    calc
      _ ≤ epsilon^2 * (r:ℝ) := hb
      _ ≤ epsilon^2 * (570200*((L:ℝ)+1)) :=
        mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans hl)
          (by positivity)
      _ = _ := mul_left_comm _ _ _
  exact le_of_sq_le_sq hs (by positivity)

theorem scale_bound (hs : Scale K U) : ∀ r : ℕ, 2^U ≤ r →
    1000 ≤ r ∧ 100*(Nat.log 2 r+1) ≤ r ∧ 1 ≤ r/(100*(K+1)) ∧
    CollatzUniformPrefixBound.cost K r ≤ 2*((K:ℝ)+1) * epsilon := by
  intro r hr
  let L := r / (100*(K+1))
  have hd : 100*(K+1) ≤ 570200 := by have := hs.bound; omega
  have hp : (2:ℕ)^130 ≤ r := (Nat.pow_le_pow_right (by decide) hs.large).trans hr
  have hL : 2^110 ≤ L := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 100*(K+1))).mpr
    exact (Nat.mul_le_mul_left _ hd).trans ((by norm_num : (2:ℕ)^110 * 570200 ≤ 2^130).trans hp)
  have h1000 : 1000 ≤ r := le_trans (by norm_num : 1000 ≤ (2:ℕ)^130) hp
  have hz : 0 < r := (by decide : 0 < 1000).trans_le h1000
  have hm : U ≤ Nat.log 2 r := Nat.le_log_of_pow_le (by decide : 1 < 2) hr
  have hg := (log_bound _ (hs.large.trans hm)).trans (Nat.pow_log_le_self 2 hz.ne')
  have hl : (r:ℝ)+1 ≤ 570200*((L:ℝ)+1) := by
    have hu : r < (L+1)*(100*(K+1)) :=
      (Nat.div_lt_iff_lt_mul (by positivity : 0 < 100*(K+1))).mp (Nat.lt_succ_self L)
    have hh := hu.trans_le (Nat.mul_le_mul_left _ hd)
    rw [Nat.mul_comm] at hh
    exact_mod_cast Nat.succ_le_of_lt hh
  refine ⟨h1000, hg, le_trans (by norm_num : 1 ≤ (2:ℕ)^110) hL, ?_⟩
  have ha := geometric_term hL hl
  have hb := forced_term hs hz hm hl
  change (((K+1:ℕ):ℝ)) * (((r:ℝ)+1)*(3/2)*(121/128:ℝ)^L +
    (13*((Nat.log 2 r+1:ℕ):ℝ)+1)^K / Real.sqrt ((L:ℝ)+1)) ≤ _
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_left (add_le_add ha hb)
    (by positivity : (0:ℝ) ≤ K+1)).trans ?_
  exact le_of_eq (by ring)

#print axioms scale_bound
end CollatzDeltaOne.Positive.Sharp.Ladder
end
