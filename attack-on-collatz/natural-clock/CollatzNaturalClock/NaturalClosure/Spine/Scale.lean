import CollatzNaturalClock.NaturalClosure.Spine.Variation

namespace CollatzNaturalClock.BX106d

open CollatzNaturalClock.BX106b

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

/-- At the indicated symbolic threshold the exponential of the phase
    divided by eight dominates the seventh power. The upper bound follows
    from the elementary tangent inequality at half the logarithm. -/
private theorem log_window {x : ℝ} (hx : Real.exp 100000000 ≤ x) :
    100000000 ≤ x ∧ 100000000 ≤ Real.log x ∧ Real.log x ^ 2 ≤ 4*x ∧
    x^7 ≤ Real.exp (β * Real.log x ^ 2 / 8) := by
  have hp := lt_of_lt_of_le (Real.exp_pos _) hx
  have ha : 100000000 ≤ x := by linarith only [hx, Real.add_one_le_exp 100000000]
  have hl := Real.log_le_log (Real.exp_pos _) hx
  rw [Real.log_exp] at hl
  have hn : 0 ≤ Real.log x := by linarith only [hl]
  refine ⟨ha, hl, ?_, ?_⟩
  · have hh : Real.log x / 2 ≤ Real.exp (Real.log x / 2) := by
      linarith only [Real.add_one_le_exp (Real.log x / 2)]
    have hs := mul_self_le_mul_self (show 0 ≤ Real.log x / 2 by positivity) hh
    rw [← Real.exp_add, show Real.log x / 2 + Real.log x / 2 = Real.log x by ring,
      Real.exp_log hp] at hs
    linarith only [hs]
  · calc
      _ = Real.exp (Real.log (x^7)) := (Real.exp_log (by positivity)).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        rw [Real.log_pow, Nat.cast_ofNat]
        unfold β
        linarith only [hn, mul_le_mul_of_nonneg_right hl hn]

private theorem cost_power {B k : ℕ} {t : ℝ}
    (ht : 100000000 ≤ t) (hk : (k:ℝ) ≤ 9*t) (hB : (3:ℝ)^B ≤ t) :
    2*(P k:ℝ)*cost B k ≤ t^7 := by
  have ht₀ : 0 ≤ t := by linarith only [ht]
  have h₁ : (k:ℝ)+1 ≤ 11*t := by linarith only [ht, hk]
  have h₂ : (k:ℝ)+2 ≤ 11*t := by linarith only [ht, hk]
  have h₃ : 2*((94*k/100:ℕ):ℝ)+1 ≤ 19*t := by
    have hu : ((94*k/100:ℕ):ℝ) ≤ k := by exact_mod_cast (show 94*k/100 ≤ k by omega)
    linarith only [ht, hk, hu]
  have hP : (P k:ℝ) ≤ (11*t)*((11*t)*(11*t)) := by
    unfold P
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    exact mul_le_mul h₁ (mul_le_mul h₁ h₂ (by positivity) (by positivity))
      (by positivity) (by positivity)
  have hc : cost B k ≤ 4*(11*t)*(19*t)*(16*t) := by
    unfold cost
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 4)) h₃
      (by positivity) (by positivity)) (mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ) ≤ 16))
      (by positivity) (by positivity)
  calc
    _ ≤ 2*((11*t)*((11*t)*(11*t))) * (4*(11*t)*(19*t)*(16*t)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hP (by norm_num)) hc
        (cost_nonneg B k) (by positivity)
    _ ≤ _ := by
      have h₆ : 0 ≤ t^6 := by positivity
      linarith only [h₆, mul_le_mul_of_nonneg_right ht h₆]

/-- Every fixed intercept admits one threshold for all four scalar
    comparisons. The cut geometry gives k/9 ≤ bits k ≤ 2k. -/
theorem scale_eventual (B : ℕ) : ∃ J : ℕ, ∀ k : ℕ, J ≤ k → Scale B k := by
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp 100000000)
  refine ⟨9*(N + 3^B), ?_⟩
  intro k hk
  have hlo : k ≤ 9*bits k := by unfold bits; omega
  have hhi : bits k ≤ 2*k := by unfold bits; omega
  have hsum : N + 3^B ≤ bits k :=
    Nat.le_of_mul_le_mul_left (hk.trans hlo) (by decide : 0 < 9)
  have hN' : (N:ℝ) ≤ bits k := by
    exact_mod_cast ((Nat.le_add_right N (3^B)).trans hsum)
  have hB : (3:ℝ)^B ≤ bits k := by
    exact_mod_cast ((Nat.le_add_left (3^B) N).trans hsum)
  have hk' : (k:ℝ) ≤ 9*(bits k:ℝ) := by exact_mod_cast hlo
  have hu : (bits k:ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast hhi
  obtain ⟨ht,_,hs,hp⟩ := log_window (hN.le.trans hN')
  change (bits k:ℝ)^7 ≤ Real.exp (exponent k) at hp
  refine ⟨by linarith only [ht], ?_, ?_, ?_, (cost_power ht hk' hB).trans hp⟩
  · have h₅ : (32:ℝ) ≤ (bits k:ℝ)^5 := by
      calc
        _ = (2:ℝ)^5 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith only [ht]) _
    calc
      _ ≤ (bits k:ℝ)^5*(bits k:ℝ)^2 := mul_le_mul_of_nonneg_right h₅ (by positivity)
      _ = (bits k:ℝ)^7 := by ring
      _ ≤ _ := hp
  · unfold exponent phase β
    linarith only [hs, ht]
  · unfold exponent phase β
    linarith only [hs, hu, ht]

/-- The two numerical side conditions of the descent hold past the same
    threshold as the logarithmic estimates. -/
theorem descent_scalars {r : ℕ} (hr : Real.exp 100000000 ≤ (r:ℝ)) :
    6 ≤ Real.exp (10*β*Real.log (r:ℝ)) ∧
    2 * Real.exp (-(r:ℝ)/1000) * Real.exp (phase r) ≤ 1/2 := by
  obtain ⟨ht,hl,hs,_⟩ := log_window hr
  constructor
  · have h := Real.add_one_le_exp (10*β*Real.log (r:ℝ))
    unfold β at h ⊢
    linarith only [h,hl]
  · rw [mul_assoc, ← Real.exp_add,
        show -(r:ℝ)/1000 + phase r = -((r:ℝ)/1000 - phase r) by ring,
        Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have h := Real.add_one_le_exp ((r:ℝ)/1000 - phase r)
    unfold phase β at h ⊢
    linarith only [h,ht,hs]

/-- A normalized primitive envelope with the shorter-length recurrence
    supplies Descent after enlarging its initial range. -/
theorem descent_of_split {f : ℕ → ℝ} {S : ℕ} (hunit : ∀ r : ℕ, f r ≤ 1)
    (hsplit : ∀ r : ℕ, S < r → ∃ s : ℕ, s < r ∧
      Real.log (r:ℝ) ≤ Real.log (s:ℝ) + 3 ∧
      f r ≤ 3 * Real.exp (-16*β*Real.log (r:ℝ)) * f s +
        2 * Real.exp (-(r:ℝ)/1000)) :
    ∃ R : ℕ, S ≤ R ∧ Descent f R := by
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp 100000000)
  have ht : ∀ r : ℕ, N+S+1 < r → Real.exp 100000000 ≤ (r:ℝ) := by
    intro r hr
    exact hN.le.trans (by exact_mod_cast (show N ≤ r by omega))
  refine ⟨N+S+1, by omega, ?_⟩
  refine ⟨by omega, fun r _ => hunit r, ?_, ?_, ?_⟩
  · exact fun r hr => (descent_scalars (ht r hr)).1
  · exact fun r hr => (descent_scalars (ht r hr)).2
  · exact fun r hr => hsplit r (by omega)

/-- No independent scalar hypothesis is needed to assemble Analysis. -/
theorem analysis_of_expansions {B S R : ℕ} {f : ℕ → ℝ} (hd : Descent f R)
    (he : ∀ e m d k : ℕ, d ≤ m → S ≤ k → k < m →
      Nonempty (Expansion f R e B m d k)) :
    ∃ J : ℕ, S ≤ J ∧ Analysis B J := by
  obtain ⟨N,hN⟩ := scale_eventual B
  refine ⟨N+S, by omega, ?_⟩
  unfold Analysis
  refine ⟨f, R, hd, ?_, ?_⟩
  · exact fun k hk => hN k (by omega)
  · exact fun e m d k hm hk hkm => he e m d k hm (by omega) hkm

end
end CollatzNaturalClock.BX106d
