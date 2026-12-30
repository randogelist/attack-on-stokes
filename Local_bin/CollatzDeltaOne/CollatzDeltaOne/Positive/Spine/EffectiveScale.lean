import CollatzUniformPrefixBound.Spine.Scale

/-!
Explicit cutoffs for the carry budget. The geometric bound replaces
-log q by 1 - q so the formulas use rational arithmetic for rational
parameters. Only the proof passes through the real exponential.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Effective
open CollatzUniformPrefixBound
open ConditionalClosure.Reciprocal20
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def geom (k : ℕ) (q : ℝ) : ℝ :=
  expConstant k * q⁻¹ / (1 - q)^k

theorem geom_bound (k : ℕ) {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    0 ≤ geom k q ∧ ∀ n : ℕ, ((n:ℝ)+1)^k * q^n ≤ geom k q := by
  let c := -Real.log q
  have hp : 0 < 1 - q := sub_pos.mpr hq'
  have hl : 1 - q ≤ c := by
    unfold c
    linarith only [Real.log_le_sub_one_of_pos hq]
  have hc : 0 < c := hp.trans_le hl
  have heq : Real.exp c = q⁻¹ := by
    unfold c
    rw [Real.exp_neg, Real.exp_log hq]
  have hn : 0 ≤ expConstant k * q⁻¹ :=
    mul_nonneg (expConstant_pos k).le (inv_nonneg.mpr hq.le)
  refine ⟨div_nonneg hn (pow_nonneg hp.le k), ?_⟩
  intro n
  have hu : expConstant k * Real.exp c / c^k ≤ geom k q := by
    rw [heq]
    exact div_le_div_of_nonneg_left hn (pow_pos hp k) (pow_le_pow_left₀ hp.le hl k)
  refine le_trans ?_ hu
  have he : Real.exp (c * ((n:ℝ)+1)) * q^n = Real.exp c := by
    rw [mul_add, mul_one, Real.exp_add, mul_comm c, Real.exp_nat_mul, heq]
    rw [mul_right_comm, ← mul_pow, inv_mul_cancel₀ hq.ne', one_pow, one_mul]
  rw [le_div_iff₀ (by positivity)]
  let v := c * ((n:ℝ)+1)
  have hv : 0 ≤ v := by unfold v; positivity
  calc
    _ = v ^ k * q^n := by dsimp [v]; rw [mul_pow]; ring
    _ ≤ expConstant k * Real.exp (v/2) * q^n :=
      mul_le_mul_of_nonneg_right (poly_exp k hv) (by positivity)
    _ ≤ expConstant k * Real.exp v * q^n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith)) (expConstant_pos _).le) (by positivity)
    _ = _ := by
      change expConstant k * Real.exp (c * ((n:ℝ)+1)) * q^n = _
      rw [mul_assoc, he]

def geomCut (k : ℕ) (q A ε : ℝ) : ℕ :=
  Nat.ceil (A * geom (k+1) q / ε)

theorem geom_small (k : ℕ) {q A ε : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hA : 0 ≤ A) (he : 0 < ε) :
    ∀ n : ℕ, geomCut k q A ε ≤ n → A * ((n:ℝ)+1)^k * q^n ≤ ε := by
  intro n hn
  have hJ : A * geom (k+1) q / ε ≤ (geomCut k q A ε : ℝ) := Nat.le_ceil _
  have hh : A * geom (k+1) q ≤ ((n:ℝ)+1)*ε :=
    (div_le_iff₀ he).mp (hJ.trans
      ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one)))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)+1)
  calc
    _ = A * (((n:ℝ)+1)^(k+1)*q^n) := by rw [pow_succ]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left ((geom_bound (k+1) hq hq').2 n) hA).trans hh

private def binaryCut (k : ℕ) (A ε : ℝ) : ℕ :=
  2 ^ geomCut k (1/2) A ε

private theorem binary_small (k : ℕ) {A ε : ℝ} (hA : 0 ≤ A) (he : 0 < ε) :
    ∀ r : ℕ, binaryCut k A ε ≤ r → A * ((Nat.log 2 r:ℝ)+1)^k ≤ ε * r := by
  intro r hr
  unfold binaryCut at hr
  let m := Nat.log 2 r
  have hm : geomCut k (1/2) A ε ≤ m := Nat.le_log_of_pow_le (by decide : 1 < 2) hr
  have hp : (2:ℝ)^m ≤ (r:ℝ) := by
    have hr' : r ≠ 0 := (lt_of_lt_of_le (by positivity) hr).ne'
    exact_mod_cast Nat.pow_log_le_self 2 hr'
  have hb := geom_small k (by norm_num : (0:ℝ)<1/2) (by norm_num) hA he m hm
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left hp he.le)

def cutoff (K : ℕ) (δ : ℝ) : ℕ :=
  let d := 100*(K+1)
  let ε := δ / (2 * ((K+1:ℕ):ℝ))
  let T := geomCut 1 (121/128) ((d:ℝ)*(3/2)) ε
  max (max 1000 (binaryCut 1 100 1))
    (max (binaryCut (2*K) ((d:ℝ)*14^(2*K)) (ε^2)) ((T+1)*d))

/-- A direct logarithmic estimate may replace the generic geometric cutoff. -/
theorem cutoff_from (K : ℕ) {δ : ℝ} (hd : 0 < δ) (r : ℕ)
    (h1000 : 1000 ≤ r) (hj : 100 * (Nat.log 2 r+1) ≤ r)
    (hh : ((100*(K+1) : ℕ):ℝ)*14^(2*K) * ((Nat.log 2 r:ℝ)+1)^(2*K) ≤
      (δ / (2 * ((K+1:ℕ):ℝ)))^2 * r)
    (htprod : (geomCut 1 (121/128) (((100*(K+1):ℕ):ℝ)*(3/2))
      (δ / (2 * ((K+1:ℕ):ℝ))) + 1) * (100*(K+1)) ≤ r) :
    1000 ≤ r ∧ 100*(Nat.log 2 r+1) ≤ r ∧ 1 ≤ r/(100*(K+1)) ∧ cost K r ≤ δ := by
  let d := 100*(K+1)
  have dp : 0 < d := by unfold d; positivity
  let ε := δ / (2 * ((K+1:ℕ):ℝ))
  have ep : 0 < ε := by unfold ε; positivity
  let T := geomCut 1 (121/128) ((d:ℝ)*(3/2)) ε
  have hT := geom_small 1 (by norm_num : (0:ℝ) < 121/128)
    (by norm_num) (by positivity : 0 ≤ (d:ℝ)*(3/2)) ep
  let L := r/d
  let g := Nat.log 2 r + 1
  have ht : T+1 ≤ L := (Nat.le_div_iff_mul_le dp).mpr htprod
  have hl : (r:ℝ)+1 ≤ (d:ℝ)*((L:ℝ)+1) := by
    have hb : r < (L+1)*d := (Nat.div_lt_iff_lt_mul dp).mp (Nat.lt_succ_self L)
    rw [mul_comm]
    exact_mod_cast (show r+1 ≤ (L+1)*d from hb)
  refine ⟨h1000, hj, show 1 ≤ L from le_trans (Nat.succ_pos T) ht, ?_⟩
  have ha : ((r:ℝ)+1)*(3/2)*(121/128:ℝ)^L ≤ ε := by
    have h := hT L ((Nat.le_succ T).trans ht)
    rw [pow_one] at h
    refine le_trans ?_ h
    rw [mul_right_comm (d:ℝ) (3/2)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hl (by norm_num)) (by positivity)
  have hb : (13*(g:ℝ)+1)^K / Real.sqrt ((L:ℝ)+1) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    have hg' : 13*(g:ℝ)+1 ≤ 14*((Nat.log 2 r:ℝ)+1) := by
      unfold g
      push_cast
      linarith only [Nat.cast_nonneg (α := ℝ) (Nat.log 2 r)]
    have hs : ((13*(g:ℝ)+1)^K)^2 ≤ (ε * Real.sqrt ((L:ℝ)+1))^2 := by
      rw [← pow_mul, mul_comm K 2, mul_pow ε, Real.sq_sqrt (by positivity)]
      apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr dp : (0:ℝ) < d)
      calc
        _ ≤ (d:ℝ) * (14*((Nat.log 2 r:ℝ)+1))^(2*K) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hg' _) (by positivity)
        _ ≤ ε^2*r := by rw [mul_pow,← mul_assoc]; exact hh
        _ ≤ _ := by
          rw [mul_left_comm (d:ℝ)]
          exact mul_le_mul_of_nonneg_left (by linarith only [hl]) (by positivity)
    exact le_of_sq_le_sq hs (by positivity)
  change ((K+1:ℕ):ℝ) * (((r:ℝ)+1)*(3/2)*(121/128:ℝ)^L +
    (13*(g:ℝ)+1)^K / Real.sqrt ((L:ℝ)+1)) ≤ δ
  refine (mul_le_mul_of_nonneg_left (add_le_add ha hb) (by positivity :
    0 ≤ ((K+1:ℕ):ℝ))).trans_eq ?_
  unfold ε
  field_simp
  <;> ring

theorem cutoff_bound (K : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ r : ℕ, cutoff K δ ≤ r →
      1000 ≤ r ∧ 100*(Nat.log 2 r+1) ≤ r ∧ 1 ≤ r/(100*(K+1)) ∧ cost K r ≤ δ := by
  intro r hr
  let d := 100*(K+1)
  let ε := δ / (2 * ((K+1:ℕ):ℝ))
  have ep : 0 < ε := by unfold ε; positivity
  let T := geomCut 1 (121/128) ((d:ℝ)*(3/2)) ε
  have hJ := binary_small 1 (by norm_num : (0:ℝ) ≤ 100) (by norm_num : (0:ℝ) < 1)
  have hH := binary_small (2*K)
    (by positivity : 0 ≤ (d:ℝ)*14^(2*K)) (by positivity : 0 < ε^2)
  change max (max 1000 (binaryCut 1 100 1))
    (max (binaryCut (2*K) ((d:ℝ)*14^(2*K)) (ε^2)) ((T+1)*d)) ≤ r at hr
  obtain ⟨hr₁, hr₂⟩ := max_le_iff.mp hr
  obtain ⟨h1000, hj⟩ := max_le_iff.mp hr₁
  obtain ⟨hh, htprod⟩ := max_le_iff.mp hr₂
  have hg := hJ r hj
  rw [pow_one, one_mul] at hg
  exact cutoff_from K hd r h1000 (by exact_mod_cast hg) (hH r hh) htprod

end CollatzDeltaOne.Positive.Effective
end
