import CollatzDeltaOne.Positive.Windows.Energy

/-!
For a slice outside the central band, use the squared tilt (1+u)^2
or its reciprocal. The two choices give the same symmetric moment.
We take logarithms only after removing the cardinality from the target,
so the argument also applies to empty slices.
-/

noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Central
open CollatzUniformPrefixBound
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 550

private theorem log_budget {n : ℝ} (hn : 2^336 ≤ n) :
    11 * Real.log n ≤ n * (1 / 2^161)^2 := by
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity : (0:ℝ) < 2^336) hn
  have hx : 1 ≤ n / 2^336 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact hn
  have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have he := Real.log_le_sub_one_of_pos (by positivity : 0 < n / 2^336)
  rw [Real.log_div hn0.ne' (by positivity), Real.log_pow, Nat.cast_ofNat] at he
  rw [show n * (1 / 2^161)^2 = 16384 * (n / 2^336) by ring]
  linarith only [hx, ht, he]

private theorem log_tilt {n s d u : ℝ} (hu : 0 < u) (hu' : u ≤ 1/3)
    (hs : 0 ≤ s) (hsn : s ≤ n) (hd : 2*n*u ≤ d)
    (hb : 11 * Real.log n ≤ n * u^2) :
    11 * Real.log n + s * Real.log ((1+(1+u)^2)/(2*(1+u))) ≤ d * Real.log (1+u) := by
  have hn := hs.trans hsn
  have hlow : 3/4 * u ≤ Real.log (1+u) := by
    have ht := Real.log_le_sub_one_of_pos (by positivity : 0 < (1+u)⁻¹)
    rw [Real.log_inv] at ht
    have hi : (1+u)⁻¹ ≤ 1 - 3/4 * u := by
      rw [← one_div, div_le_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left hu' hu.le]
    linarith only [ht, hi]
  have hhigh : Real.log ((1+(1+u)^2)/(2*(1+u))) ≤ u^2/2 := by
    refine (Real.log_le_sub_one_of_pos (by positivity : 0 < (1+(1+u)^2)/(2*(1+u)))).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    nlinarith only [show 0 ≤ u^3 by positivity]
  calc
    _ ≤ n * u^2 + n * (u^2/2) :=
      add_le_add hb ((mul_le_mul_of_nonneg_left hhigh hs).trans
        (mul_le_mul_of_nonneg_right hsn (by positivity)))
    _ = (2*n*u) * (3/4*u) := by ring
    _ ≤ _ := mul_le_mul hd hlow (by positivity) ((by positivity : 0 ≤ 2*n*u).trans hd)

private theorem from_tilt {n s i : ℕ} {a : ℝ} (hn : 0 < (n:ℝ)) (ha : 0 < a)
    (h : 11 * Real.log n + (s:ℝ) * Real.log ((1+a^2)/(2*a)) ≤
      (2*(i:ℝ)-(s:ℝ)) * Real.log a) :
    (n:ℝ)^11 * ((slice s i).card:ℝ) ≤ (2:ℝ)^s := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (a^2)^i)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (CollatzUniformPrefixBound.tilt s i (sq_nonneg a))
    (by positivity : 0 ≤ (n:ℝ)^11)).trans ?_
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at h
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow, Nat.cast_ofNat]
  linarith only [h]

theorem tail {n s i : ℕ} (hn : 2^336 ≤ n) (hs : s ≤ n)
    (hfar : (2:ℝ) * ((n:ℝ)/2^161) < |2*(i:ℝ)-(s:ℝ)|) :
    (n:ℝ)^11 * ((slice s i).card:ℝ) ≤ (2:ℝ)^s := by
  let u := (1:ℝ) / 2^161
  let a := 1+u
  have hu : 0 < u := by unfold u; positivity
  have ha : 0 < a := by unfold a; positivity
  have hn' : (2:ℝ)^336 ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity : (0:ℝ) < 2^336) hn'
  have hd : 2*(n:ℝ)*u ≤ |2*(i:ℝ)-(s:ℝ)| := by
    refine le_trans (le_of_eq ?_) hfar.le
    unfold u
    ring
  have h : 11 * Real.log n + (s:ℝ) * Real.log ((1+a^2)/(2*a)) ≤
      |2*(i:ℝ)-(s:ℝ)| * Real.log a :=
    log_tilt hu (by norm_num [u]) (Nat.cast_nonneg s) (Nat.cast_le.mpr hs) hd (log_budget hn')
  by_cases hp : 0 ≤ 2*(i:ℝ)-(s:ℝ)
  · rw [abs_of_nonneg hp] at h
    exact from_tilt hn0 ha h
  · have he : (1+(a⁻¹)^2)/(2*a⁻¹) = (1+a^2)/(2*a) := by
      field_simp <;> ring
    refine from_tilt hn0 (inv_pos.mpr ha) ?_
    rw [he, Real.log_inv]
    rw [abs_of_neg (lt_of_not_ge hp)] at h
    exact h.trans_eq (by ring)

end CollatzDeltaOne.Positive.Windows.Central
end
