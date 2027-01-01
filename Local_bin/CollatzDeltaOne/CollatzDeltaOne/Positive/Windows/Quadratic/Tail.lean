import CollatzDeltaOne.Positive.Windows.Peak.Tail

/-!
For a slice outside the central band, use the squared tilt (1+u)^2
or its reciprocal. The two choices give the same symmetric moment.
We take logarithms only after removing the cardinality from the target,
so the argument also applies to empty slices.
-/

noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Quadratic
open CollatzUniformPrefixBound
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 550

private theorem log_budget {n : ℝ} (hn : 2^274 ≤ n) :
    11 * Real.log n ≤ n * (1 / 2^131)^2 := by
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity : (0:ℝ) < 2^274) hn
  have hx : 1 ≤ n / 2^274 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact hn
  have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have he := Real.log_le_sub_one_of_pos (by positivity : 0 < n / 2^274)
  rw [Real.log_div hn0.ne' (by positivity), Real.log_pow, Nat.cast_ofNat] at he
  rw [show n * (1 / 2^131)^2 = 4096 * (n / 2^274) by ring]
  linarith only [hx, ht, he]

theorem outer_tail {n s i : ℕ} (hn : 2^274 ≤ n) (hs : s ≤ n)
    (hfar : (2:ℝ) * ((n:ℝ)/2^131) < |2*(i:ℝ)-(s:ℝ)|) :
    (n:ℝ)^11 * ((slice s i).card:ℝ) ≤ (2:ℝ)^s := by
  let u := (1:ℝ) / 2^131
  let a := 1+u
  have hu : 0 < u := by unfold u; positivity
  have ha : 0 < a := by unfold a; positivity
  have hn' : (2:ℝ)^274 ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity : (0:ℝ) < 2^274) hn'
  have hd : 2*(n:ℝ)*u ≤ |2*(i:ℝ)-(s:ℝ)| := by
    refine le_trans (le_of_eq ?_) hfar.le
    unfold u
    ring
  have h : 11 * Real.log n + (s:ℝ) * Real.log ((1+a^2)/(2*a)) ≤
      |2*(i:ℝ)-(s:ℝ)| * Real.log a :=
    Peak.log_tilt hu (by norm_num [u]) (Nat.cast_nonneg s) (Nat.cast_le.mpr hs) hd (log_budget hn')
  by_cases hp : 0 ≤ 2*(i:ℝ)-(s:ℝ)
  · rw [abs_of_nonneg hp] at h
    exact Peak.from_tilt hn0 ha h
  · have he : (1+(a⁻¹)^2)/(2*a⁻¹) = (1+a^2)/(2*a) := by
      field_simp <;> ring
    refine Peak.from_tilt hn0 (inv_pos.mpr ha) ?_
    rw [he, Real.log_inv]
    rw [abs_of_neg (lt_of_not_ge hp)] at h
    exact h.trans_eq (by ring)

end CollatzDeltaOne.Positive.Windows.Quadratic
end
