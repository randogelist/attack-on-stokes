import CollatzPrefixCount.Spine.Maximum
import CollatzPrefixCount.Spine.Mix

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ConditionalClosure.Reciprocal20
open Real

def rateAt (Y : ℕ) (v : ℝ) : ℝ :=
  (prefixCount (OrbitTail Y) ⌊exp v⌋₊ : ℝ) / exp v

theorem rateAt_one (Y : ℕ) (v : ℝ) : rateAt Y v ≤ 1 := by
  apply (div_le_one₀ (Real.exp_pos v)).mpr
  exact (Nat.cast_le.mpr (prefix_le (OrbitTail Y) ⌊exp v⌋₊)).trans
    (Nat.floor_le (Real.exp_pos _).le)

theorem rateAt_short {A : ℝ} (hA : 0 ≤ A) (hs : ShortTail A)
    {Y : ℕ} (hY : 1 ≤ Y) (v : ℝ) (hv : v ≤ scale Y + log 2) :
    rateAt Y v ≤ A * (Y : ℝ) ^ (-gamma20) := by
  have hf := Nat.floor_le (Real.exp_pos v).le
  have hx : (⌊exp v⌋₊ : ℝ) ≤ 2 * exp (scale Y) := by
    refine hf.trans ((Real.exp_le_exp.mpr hv).trans ?_)
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm]
  apply (div_le_iff₀ (Real.exp_pos v)).mpr
  exact (hs Y _ hY hx).trans (mul_le_mul_of_nonneg_left hf
    (mul_nonneg hA (Real.rpow_nonneg (Nat.cast_nonneg Y) _)))

def errorFactor (r m : ℕ) (D : ℝ) : ℝ :=
  (4 * expConstant (r+m) + D * 2 * 2^m) / 3

theorem errorFactor_pos (r m : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    0 < errorFactor r m D := by
  have he := expConstant_pos (r + m)
  unfold errorFactor
  positivity

private theorem scale_average (A B x : ℝ) (hx : 0 < x) :
    (A + B / 3) / x = (A / (x / 2) + B / (3 * x / 2)) / 2 := by
  field_simp
  <;> ring

/-- All occurrence counts refer to the deterministic shortcut orbit. -/
theorem one_step {m : ℕ} {D : ℝ} (hD : 0 ≤ D) (hm : TernaryMix m D)
    (r Y : ℕ) (v : ℝ) (hv : 1 ≤ v) (hy : (Y : ℝ) ≤ v^r) :
    rateAt Y v ≤ (rateAt Y (v - log 2) + rateAt Y (v + log (3/2))) / 2
      + errorFactor r m D / v^m := by
  let Z := ⌊3 * exp v / 2⌋₊
  let B : ℝ := prefixCount (OrbitTail Y) Z
  let A : ℝ := prefixCount (OrbitTail Y) ⌊exp v / 2⌋₊
  let N : ℝ := prefixCount (OrbitTail Y) ⌊exp v⌋₊
  let O : ℝ := oddImageCount Y Z
  have hvp : 0 < v := zero_lt_one.trans_le hv
  obtain ⟨t, hZ, ht, htp⟩ := lift_cutoff v hvp.le
  have hz : (Z : ℝ) ≤ 2 * exp v := by
    refine (Nat.floor_le (show 0 ≤ 3 * exp v / 2 by positivity)).trans ?_
    linarith only [Real.exp_pos v]
  have h₁ := mark_cost r m t hv hy ht
  have h₂ := mix_cost m t Z hD hvp.le htp hz
  have h₃ : 3 * O ≤ B + (Y : ℝ) * 2^t + D * Z / ((t : ℝ)+1)^m :=
    odd_count_bound hm Y t Z hZ (upper_cutoff v t htp)
  have h₄ : N ≤ A + O + 1 := by
    dsimp only [N, A, O, Z]
    exact_mod_cast branch_real Y (exp v) (Real.exp_pos v).le
  have hbudget : (N - (A + B/3)) * v^m ≤ errorFactor r m D * exp v := by
    have hu : 3 * (N - (A + B/3)) ≤
        ((Y : ℝ)*2^t + 3) + D * Z / ((t : ℝ)+1)^m := by linarith only [h₃, h₄]
    unfold errorFactor
    have hmul := mul_le_mul_of_nonneg_right hu (pow_nonneg hvp.le m)
    linear_combination (hmul + h₁ + h₂) / 3
  have hn : N / exp v ≤ (A + B/3) / exp v + errorFactor r m D / v^m := by
    have hh := (div_le_div_iff₀ (Real.exp_pos v) (pow_pos hvp m)).mpr hbudget
    rw [sub_div] at hh
    linarith only [hh]
  have hh : exp (v - log 2) = exp v / 2 := by
    rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have he : exp (v + log (3/2)) = 3 * exp v / 2 := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 3/2)]
    ring
  rw [scale_average A B (exp v) (Real.exp_pos v)] at hn
  unfold rateAt
  rw [hh, he]
  exact hn

theorem threshold_le {Y : ℕ} (hY : 1 ≤ Y) {v : ℝ} (hv : scale Y ≤ v) :
    (Y : ℝ) ≤ v ^ (100000 : ℕ) := by
  have he : scale Y ^ (100000 : ℕ) = (Y : ℝ) := by
    unfold scale
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg Y : (0 : ℝ) ≤ Y),
      show (1 : ℝ) / 100000 * ((100000 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  exact he.symm.le.trans (pow_le_pow_left₀ (scale_pos hY).le hv _)

def drift : ℝ := (log 2 - log (3 / 2)) / 2

theorem drift_pos : 0 < drift := by
  exact half_pos (sub_pos.mpr (Real.log_lt_log (by norm_num : (0 : ℝ) < 3/2)
    (by norm_num : (3 : ℝ)/2 < 2)))

theorem scaled_cost (E v μ : ℝ) (a : ℕ) (ha : 0 < a) (hμ : 0 < μ) :
    E / v^(a+1) = E / ((a : ℝ) * μ) * ((a : ℝ) * μ / v^(a+1)) := by
  have h : (a : ℝ) * μ ≠ 0 := (mul_pos (Nat.cast_pos.mpr ha) hμ).ne'
  rw [← mul_div_assoc, div_mul_cancel₀ _ h]

/-- From a fixed exponent of ternary mixing to a uniform bound at all scales. -/
theorem prefix_from_mix {D A : ℝ} (hD : 0 ≤ D) (hm : TernaryMix 5002 D)
    (hA : 0 ≤ A) (hs : ShortTail A) :
    ∃ C : ℝ, 0 ≤ C ∧ PrefixTailBound C gamma20 := by
  let E := errorFactor 100000 5002 D
  let B := E / (((5001 : ℕ) : ℝ) * drift)
  have he : 0 < E := errorFactor_pos _ _ hD
  have hd := drift_pos
  have hb : 0 ≤ B := div_nonneg he.le (mul_nonneg (Nat.cast_nonneg _) hd.le)
  refine ⟨A + B, add_nonneg hA hb, ?_⟩
  intro Y X hY
  have hdY := scale_pos hY
  have hweights : 0 ≤ (Y : ℝ) ^ (-gamma20) := Real.rpow_nonneg (Nat.cast_nonneg Y) _
  by_cases hx : (X : ℝ) ≤ 2 * exp (scale Y)
  · exact (hs Y X hY hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb) hweights) (Nat.cast_nonneg X))
  have hX : 0 < (X : ℝ) := lt_trans (by positivity) (lt_of_not_ge hx)
  have hxlog : scale Y ≤ log (X : ℝ) := by
    have hh : exp (scale Y) < (X : ℝ) := by linarith only [Real.exp_pos (scale Y), hx]
    exact ((Real.lt_log_iff_exp_lt hX).mpr hh).le
  have hc : 0 ≤ log (3/2) := Real.log_nonneg (by norm_num)
  have hbc : log (3/2) < log 2 := Real.log_lt_log (by norm_num) (by norm_num)
  have hstep : ∀ v, scale Y + log 2 ≤ v →
      rateAt Y v ≤ (rateAt Y (v - log 2) + rateAt Y (v + log (3/2))) / 2 +
        B * (((5001 : ℕ) : ℝ) * drift / v ^ ((5001 : ℕ) + 1)) := by
    intro v hv
    have hs' : scale Y ≤ v :=
      (le_add_of_nonneg_right (hc.trans hbc.le)).trans hv
    have h := one_step hD hm 100000 Y v ((scale_one hY).trans hs') (threshold_le hY hs')
    rw [show B * (((5001 : ℕ) : ℝ) * drift / v ^ ((5001 : ℕ)+1)) =
          E / v^((5001 : ℕ)+1) from (scaled_cost E v drift 5001 (by norm_num) hd).symm]
    exact h
  have hfull := global_comparison (rateAt Y) 5001 hdY hc hbc hb (rateAt_one Y)
    (fun v _ hv => rateAt_short hA hs hY v hv) hstep (log (X : ℝ)) hxlog
  rw [scale_identity hY, ← add_mul, rateAt, Real.exp_log hX, Nat.floor_natCast] at hfull
  exact (div_le_iff₀ hX).mp hfull

end ConditionalClosure.Reciprocal20
end
