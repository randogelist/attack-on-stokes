-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import Level.Five.ClockRanges
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Two clocks for a return to a lower band

The same binary prefix is measured relative to two reference heights.
The accelerated clock uses the upper endpoint B of the band. The
ordinary clock uses the terminal value b, so the available height at
the routed seed is at least as large. Both estimates retain the full
contribution of the seed height to the logarithmic budget.
-/

@[expose] public section
namespace CollatzLocal.Gate

open CollatzLocal.Five CollatzPosDens.Level.FixedTime

private theorem ratio_margin {x : ℝ} (hx : 0 ≤ Real.logb 2 x) :
    (1 + 0.000000142) * Real.logb 2 x ≤ clockGamma * (3.47606 * Real.log x) := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnum : (1 + 0.000000142 : ℝ) ≤ 3.47606 * (clockGamma * Real.log 2) := by
    rw [clockGamma_log]
    linarith only [Real.log_two_gt_d9, Real.log_three_lt_d9]
  rw [Real.logb, le_div_iff₀ hp, zero_mul] at hx
  rw [Real.logb, ← mul_div_assoc, div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_right hnum hx]

/-- A single reference height gives a bound for each clock. The second
bound reserves the entire ordinary cost allowed for the seed. -/
private theorem ratio_clocks {L D r : ℕ} {P τ x : ℝ} (hP : 0 ≤ P) (hτ : 0 ≤ τ)
    (hsum : P + τ = Real.logb 2 x)
    (hlen : (L : ℝ) ≤ P + L3 * D + 1)
    (hbudget : ClockBudget P τ r ((D : ℝ) - L / 2)) :
    ((D + r : ℕ) : ℝ) ≤ 3.47606 * Real.log x ∧
    ((L + D : ℕ) : ℝ) + (τ + 3 * (r : ℝ)) ≤ 10.42818 * Real.log x := by
  set Δ := max ((D : ℝ) - L / 2) 0 with hΔ
  have hd : (D : ℝ) - L / 2 ≤ Δ := le_max_left _ _
  have hd0 : 0 ≤ Δ := le_max_right _ _
  let C := (P + 2 * Δ + 1) / clockGamma
  have he : clockGamma * C = P + 2 * Δ + 1 := mul_div_cancel₀ _ clockGamma_pos.ne'
  have hc : (D : ℝ) ≤ C := by
    apply (mul_le_mul_iff_of_pos_left clockGamma_pos).mp
    rw [he, clockGamma]
    linarith only [hlen, hd]
  have hl : (L : ℝ) + D ≤ 3 * C := by
    have h3 : 0 ≤ L3 := Real.logb_nonneg (by norm_num) (by norm_num)
    have he' := he
    rw [clockGamma] at he'
    linarith only [hlen, hc, hd0, he', mul_le_mul_of_nonneg_left hc h3]
  have hcap : C + r + τ / 3 ≤ 3.47606 * Real.log x := by
    apply (mul_le_mul_iff_of_pos_left clockGamma_pos).mp
    have hmargin := ratio_margin ((add_nonneg hP hτ).trans_eq hsum)
    rw [← hsum] at hmargin
    unfold ClockBudget at hbudget
    rw [← hΔ] at hbudget
    linarith only [he, hbudget, hmargin, hτ]
  push_cast
  exact ⟨by linarith only [hc, hcap, hτ], by linarith only [hl, hcap]⟩

/-- The two paths reach the same b. Their time bounds use n/B and n/b,
respectively, for any routed seed within the uniform step allowance. -/
theorem route_times {n b B t r k : ℕ} {S : ℝ} {v : BWord}
    (hb : 0 < b) (hbB : b ≤ B) (ht : Odd t) (ht0 : 1024 ≤ t)
    (hτ : 3740000000 ≤ Real.logb 2 ((t : ℝ) / B)) (hsteps : r ≤ 6000000)
    (he : collatzAccel^[r] t = b) (ho : collatz^[k] t = b)
    (hk : (k : ℝ) ≤ Real.logb 2 ((t : ℝ) / b) + 3 * (r : ℝ))
    (hs : bsrc v t = (n : ℚ)) (hn : Odd n) (hl : v.getLast? = some true)
    (hoff : (boff v : ℝ) ≤ 1) (hY : 0.21 * S + 1 ≤ Yv v)
    (hr : UniformRanges S ((ones v : ℝ) - v.length / 2)) :
    collatzAccel^[ones v + r] n = b ∧
    ((ones v + r : ℕ) : ℝ) ≤ 3.47606 * Real.log ((n : ℝ) / B) ∧
    collatz^[v.length + ones v + k] n = b ∧
    ((v.length + ones v + k : ℕ) : ℝ) ≤ 10.42818 * Real.log ((n : ℝ) / b) := by
  have ha := affine_identity v (t : ℚ)
  rw [hs, bwt] at ha
  have hid : (n : ℝ) * 3 ^ ones v = (t - (boff v : ℝ)) * 2 ^ v.length := by
    have h := congrArg (fun z : ℚ => (z : ℝ)) ha
    push_cast at h
    field_simp at h
    linarith only [h]
  have hlen := clock_length hn.pos (le_trans (by norm_num) ht0) hoff hid
  have hP : 0.21 * S ≤ Real.logb 2 ((n : ℝ) / t) := by
    unfold Yv at hY
    linarith only [hY, hlen]
  have hP0 : 0 ≤ Real.logb 2 ((n : ℝ) / t) := by linarith only [hP, hr.start]
  have hB : 0 < B := hb.trans_le hbB
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht.pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn.pos
  have bounds (a : ℕ) (ha : 0 < a) (haB : a ≤ B) :
      ((ones v + r : ℕ) : ℝ) ≤ 3.47606 * Real.log ((n : ℝ) / a) ∧
      ((v.length + ones v : ℕ) : ℝ) + (Real.logb 2 ((t : ℝ) / a) + 3 * (r : ℝ)) ≤
        10.42818 * Real.log ((n : ℝ) / a) := by
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    have hτ' : 3740000000 ≤ Real.logb 2 ((t : ℝ) / a) :=
      hτ.trans (Real.logb_le_logb_of_le (by norm_num) (div_pos ht' hB')
        (div_le_div_of_nonneg_left ht'.le ha' (Nat.cast_le.mpr haB)))
    have hsum : Real.logb 2 ((n : ℝ) / t) + Real.logb 2 ((t : ℝ) / a) =
        Real.logb 2 ((n : ℝ) / a) := by
      rw [Real.logb_div hn'.ne' ht'.ne', Real.logb_div ht'.ne' ha'.ne',
        Real.logb_div hn'.ne' ha'.ne']
      ring
    exact ratio_clocks hP0 (le_trans (by norm_num) hτ') hsum hlen (hr.budget hτ' hsteps hP)
  refine ⟨?_, (bounds B hB le_rfl).1, ?_, ?_⟩
  · rw [add_comm, Function.iterate_add_apply, collatzAccel_iterate_of_bsrc ht hl hs, he]
  · rw [add_comm, Function.iterate_add_apply, collatz_iterate_of_bsrc ht.pos hs, ho]
  · rw [Nat.cast_add]
    exact (add_le_add_right hk _).trans (bounds b hb hbB).2

/-- Return-time bounds for the route with 5,791,674 accelerated steps. -/
theorem times {n b B t k : ℕ} {S : ℝ} {v : BWord}
    (hb : 0 < b) (hbB : b ≤ B) (ht : Odd t) (ht0 : 1024 ≤ t)
    (hτ : 3740000000 ≤ Real.logb 2 ((t : ℝ) / B))
    (he : collatzAccel^[5791674] t = b) (ho : collatz^[k] t = b)
    (hk : (k : ℝ) ≤ Real.logb 2 ((t : ℝ) / b) + 3 * (5791674 : ℝ))
    (hs : bsrc v t = (n : ℚ)) (hn : Odd n) (hl : v.getLast? = some true)
    (hoff : (boff v : ℝ) ≤ 1) (hY : 0.21 * S + 1 ≤ Yv v)
    (hr : UniformRanges S ((ones v : ℝ) - v.length / 2)) :
    ((ones v + 5791674 : ℕ) : ℝ) ≤ 3.47606 * Real.log ((n : ℝ) / B) ∧
    collatz^[v.length + ones v + k] n = b ∧
    ((v.length + ones v + k : ℕ) : ℝ) ≤ 10.42818 * Real.log ((n : ℝ) / b) :=
  (route_times hb hbB ht ht0 hτ (by decide : 5791674 ≤ 6000000)
    he ho (by simpa only [Nat.cast_ofNat] using hk) hs hn hl hoff hY hr).2

end CollatzLocal.Gate
end
