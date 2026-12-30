import CollatzDeltaOne.Positive.Spine.EffectiveScale
import CollatzUniformPrefixBound.Spine.Phase
import Mathlib.Analysis.Real.Pi.Bounds

/-!
Test the logarithmic inequality at a single power of two, then extend it
one binary digit at a time. This avoids exponentiating a factorial estimate.
For the twelfth moment the damping quota is 2960 and the carry budget 5921.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Trimmed.Optimized
open CollatzUniformPrefixBound CollatzDeltaOne.Positive.Effective
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

/-- Bernoulli controls the ratio between consecutive values once m ≥ 2k. -/
private theorem binary_growth {k m : ℕ} (hm : 2*k ≤ m) :
    ((↑(m+1 : ℕ) : ℝ)+1)^k ≤ 2 * ((m:ℝ)+1)^k := by
  let x : ℝ := (m:ℝ)+2
  have hx : 0 < x := by unfold x; positivity
  have hk : 2 * (k:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have h₁ : (1:ℝ) / x ≤ 1 := (div_le_iff₀ hx).mpr (by
    unfold x
    linarith [Nat.cast_nonneg (α := ℝ) m])
  have h₂ : (k:ℝ) * (1 / x) ≤ 1/2 := by
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ hx (by norm_num)]
    unfold x
    linarith
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ -(1 / x) by linarith) k
  have he : 1 + -(1 / x) = ((m:ℝ)+1) / x := by
    field_simp <;> unfold x <;> ring
  rw [he, div_pow, le_div_iff₀ (by positivity)] at h
  have hl : (1:ℝ)/2 ≤ 1 + (k:ℝ)* -(1 / x) := by
    rw [mul_neg]
    linarith
  have ht := (mul_le_mul_of_nonneg_right hl (pow_nonneg hx.le k)).trans h
  rw [Nat.cast_add, Nat.cast_one, show (m:ℝ)+1+1 = x by unfold x; ring]
  linarith only [ht]

/-- Verify a binary threshold using only small inequalities at the initial exponent. -/
private theorem binary_threshold {k M a b d : ℕ} {A B D : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 < D)
    (ha : A ≤ 2^a) (hb : (B*((M:ℝ)+1))^k ≤ 2^b) (hd : D ≤ 2^d)
    (hM : a + b + d*2 = M) (hk : 2*k ≤ M)
    {r : ℕ} (hr : 2^M ≤ r) :
    (A*B^k) * ((Nat.log 2 r:ℝ)+1)^k ≤ (1/D)^2 * r := by
  have hbase : (A*B^k) * ((M:ℝ)+1)^k ≤ (1/D)^2 * (2:ℝ)^M := by
    rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    calc
      _ = A * (B*((M:ℝ)+1))^k * D^2 := by rw [mul_pow B, ← mul_assoc A]
      _ ≤ (2:ℝ)^a * (2:ℝ)^b * ((2:ℝ)^d)^2 :=
        mul_le_mul (mul_le_mul ha hb
          (by positivity) (by positivity)) (pow_le_pow_left₀ hD.le hd 2)
          (by positivity) (by positivity)
      _ = (2:ℝ)^M := by rw [← pow_mul, ← pow_add, ← pow_add, hM]
  have hstep : ∀ m : ℕ, M ≤ m →
      (A*B^k) * ((m:ℝ)+1)^k ≤ (1/D)^2 * (2:ℝ)^m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact hbase
    | succ m hm ih =>
      calc
        _ ≤ (A*B^k) * (2 * ((m:ℝ)+1)^k) :=
          mul_le_mul_of_nonneg_left (binary_growth (hk.trans hm)) (by positivity)
        _ = 2 * ((A*B^k) * ((m:ℝ)+1)^k) := mul_left_comm _ _ _
        _ ≤ 2 * ((1/D)^2 * (2:ℝ)^m) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = _ := by rw [pow_succ (2:ℝ) m]; ring
  have hm : M ≤ Nat.log 2 r := Nat.le_log_of_pow_le (by decide : 1 < 2) hr
  have hr0 : r ≠ 0 := (lt_of_lt_of_le (by positivity) hr).ne'
  have hp : (2:ℝ)^(Nat.log 2 r) ≤ (r:ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hr0
  exact (hstep _ hm).trans (mul_le_mul_of_nonneg_left hp (by positivity))

-- Group the 11842 factors into 191 blocks, each costing 1351 bits.
set_option exponentiation.threshold 1400 in
private theorem block_bits :
    ((14:ℝ)*(((258197:ℕ):ℝ)+1))^62 ≤ 2^1351 := by norm_num

theorem binary_main {r : ℕ} (hr : 2^258197 ≤ r) :
    ((592200:ℝ)*14^11842) * ((Nat.log 2 r:ℝ)+1)^11842 ≤
      (1 / (4 * (20:ℝ)^12) / (2 * ((5921+1:ℕ):ℝ)))^2 * r := by
  have hd : 1 / (4 * (20:ℝ)^12) / (2 * ((5921+1:ℕ):ℝ)) =
      1 / (4 * (20:ℝ)^12 * (2 * ((5921+1:ℕ):ℝ))) := by norm_num
  rw [hd]
  have hb : ((14:ℝ)*(((258197:ℕ):ℝ)+1))^11842 ≤ 2^258041 := by
    rw [show (11842:ℕ) = 62*191 by decide, show (258041:ℕ) = 1351*191 by decide,
      pow_mul _ 62 191, pow_mul _ 1351 191]
    exact pow_le_pow_left₀ (by positivity) block_bits 191
  exact binary_threshold (k := 11842) (M := 258197) (a := 20) (b := 258041) (d := 68)
    (A := 592200) (B := 14) (D := 4 * (20:ℝ)^12 * (2 * ((5921+1:ℕ):ℝ)))
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hb (by norm_num)
    (by decide) (by decide) hr

theorem quota : ((1+pairRho)/2)^2960 ≤ 1 / (4 * (20:ℝ)^12) := by
  have ht : (111961:ℝ)/1000000 ≤ Real.sin (π/28) := by
    refine le_trans ?_ (Real.sin_ge_sub_cube (show 0 ≤ π/28 by positivity))
    have hc : (π/28)^3 ≤ (11221/100000:ℝ)^3 :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.pi_lt_d4]) _
    linarith only [hc, Real.pi_gt_d6]
  have hs : (1+pairRho)/2 ≤ (987465:ℝ)/1000000 := by
    unfold pairRho
    rw [show π/14 = 2*(π/28) by ring, Real.cos_two_mul_eq_one_sub]
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 111961/1000000) ht 2]
  have hp : (0:ℝ) ≤ (1+pairRho)/2 := by linarith only [pairRho_nonneg]
  have h40 : ((1+pairRho)/2)^40 ≤ (603766:ℝ)/1000000 :=
    (pow_le_pow_left₀ hp hs 40).trans (by norm_num)
  calc
    ((1+pairRho)/2)^2960 = (((1+pairRho)/2)^40)^74 :=
      pow_mul ((1+pairRho)/2) 40 74
    _ ≤ ((603766:ℝ)/1000000)^74 := pow_le_pow_left₀ (pow_nonneg hp 40) h40 74
    _ ≤ 1 / (4 * (20:ℝ)^12) := by norm_num

private theorem log_small {r : ℕ} (h : 2^20 ≤ r) : 100*(Nat.log 2 r+1) ≤ r := by
  have hh := binary_threshold (k := 1) (M := 20) (a := 7) (b := 5) (d := 4)
    (A := 100) (B := 1) (D := 1)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) h
  simp only [one_pow, pow_one, mul_one, div_one, one_mul] at hh
  exact_mod_cast hh

private theorem early_small :
    (geomCut 1 (121/128) (((100*(5921+1):ℕ):ℝ)*(3/2))
      ((1 / (4 * (20:ℝ)^12)) / (2 * ((5921+1:ℕ):ℝ))) + 1) * (100*(5921+1))
        ≤ 2^160 := by
  refine le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add
    (show geomCut 1 (121/128) (((100*(5921+1):ℕ):ℝ)*(3/2))
      ((1 / (4 * (20:ℝ)^12)) / (2 * ((5921+1:ℕ):ℝ))) ≤ 2^130 from ?_) (le_refl 1))) (by norm_num)
  unfold geomCut
  apply Nat.ceil_le.mpr
  norm_num [geom, ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]

theorem carry {r : ℕ} (hr : 2^258197 ≤ r) :
    1000 ≤ r ∧ 100*(Nat.log 2 r+1) ≤ r ∧ 1 ≤ r/(100*(5921+1)) ∧
      cost 5921 r ≤ 1 / (4 * (20:ℝ)^12) := by
  have hp (n : ℕ) (hn : n ≤ 258197) : 2^n ≤ r :=
    le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hn) hr
  refine cutoff_from 5921 (δ := 1 / (4 * (20:ℝ)^12)) (by positivity) r
    ((show 1000 ≤ (2:ℕ)^20 by decide).trans (hp 20 (by decide)))
    (log_small (hp 20 (by decide))) ?_ (early_small.trans (hp 160 (by decide)))
  have eq : ((100*(5921+1):ℕ):ℝ) = 592200 := by norm_num
  rw [eq]
  exact binary_main hr

end CollatzDeltaOne.Positive.Trimmed.Optimized
end
