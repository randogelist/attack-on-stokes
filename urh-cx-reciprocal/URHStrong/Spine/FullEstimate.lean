import URHStrong.Spine.Charges
import URHStrong.Spine.PolyBound
import URHStrong.Spine.Budget

/-! The free degree parameter in the cap is independent of the size m.
The change of variable for the pole term uses a = 1/(d+1), also for d = 1. -/

set_option autoImplicit false
noncomputable section
namespace URHStrong.Moments
open Finset
open URHConditional (Code)

variable {m : ℕ}

private def A (v : Fin m → ℚ) (d : ℕ) : ℝ := (S v + V v / 2^d) * S v

private theorem W_le_A (v : Fin m → ℚ) (d : ℕ) : W v ≤ A v d := by
  have hv := V_nn v
  have hs := S_nn v
  unfold A
  rw [← S_sq, sq]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hs

private theorem B_fine (v : Fin m → ℚ) (d : ℕ) (hd : 1 ≤ d)
    {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) (1/2)) :
    |B v u| ≤ 80 * (d:ℝ)^11 * A v d := by
  have hs := S_nn v
  have hv := V_nn v
  have hsqrt : 16/5 ≤ Real.sqrt 11 := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 11)]
    norm_num
  have ha := (W_nn v).trans (W_le_A v d)
  refine (B_small v u (256 * (d:ℝ)^11 * (S v + V v / 2^d)) (by positivity)
    (fun x hx => poly_bound v d hd (u*x) (on_half hu hx))).trans ?_
  apply (div_le_iff₀ (by positivity : 0 < Real.sqrt 11)).mpr
  calc
    _ = 80 * (d:ℝ)^11 * A v d * (16/5) := by unfold A; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsqrt (by positivity)

private theorem full_pole (v : Fin m → ℚ) (d : ℕ) (hd : 1 ≤ d) :
    |pole v| ≤ (18 * (d:ℝ)) * A v d := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hn : (0:ℝ) < d := by linarith
  let a := 1 / ((d:ℝ)+1)
  have ha : 0 < a := by unfold a; positivity
  have hh : a ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have ha1 : a ≤ 1 := by linarith
  have hlo (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) a) :
      |B v (t^2)| ≤ 80 * (d:ℝ)^11 * A v d := by
    apply B_fine v d hd
    have ht2 : t^2 ≤ t := by
      rw [sq]
      exact mul_le_of_le_one_right ht.1 (ht.2.trans ha1)
    exact ⟨sq_nonneg _, ht2.trans (ht.2.trans hh)⟩
  have hap : (d:ℝ)*a ≤ 1 := by
    unfold a
    rw [mul_one_div]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hpow : ((d:ℝ)*a)^10 ≤ 1 := pow_le_one₀ (by positivity) hap
  have ha0 := (W_nn v).trans (W_le_A v d)
  refine (pole_bound v a _ ha ha1 hlo).trans ?_
  have hi : a⁻¹ - 1 = (d:ℝ) := by simp [a]
  rw [hi]
  have h₁ := mul_le_mul_of_nonneg_left hpow
    (by positivity : 0 ≤ 16 * (d:ℝ) * A v d)
  have h₂ := mul_le_mul_of_nonneg_right (W_le_A v d) hn.le
  rw [mul_pow] at h₁
  linarith only [h₁, h₂]

private def weight (d r : ℕ) : ℚ :=
  min (1 / (Nat.sqrt r : ℚ)) (80 * (d:ℚ)^11 / (r:ℚ)^6)

private theorem full_term (v : Fin m → ℚ) (d : ℕ) (hd : 1 ≤ d)
    (r : ℕ) (hr : 2 ≤ r) :
    |B v (1/(r:ℝ))| / (r:ℝ)^6 ≤ (weight d r : ℝ) * A v d := by
  unfold weight
  rcases le_total (1 / (Nat.sqrt r : ℚ)) (80 * (d:ℚ)^11 / (r:ℚ)^6) with h | h
  · rw [min_eq_left h]
    push_cast
    exact (B_coarse v r hr).trans
      (mul_le_mul_of_nonneg_left (W_le_A v d) (by positivity))
  · rw [min_eq_right h]
    push_cast
    exact (div_le_div_of_nonneg_right (B_fine v d hd (reciprocal_half r hr))
      (by positivity : 0 ≤ (r:ℝ)^6)).trans_eq (by ring)

private theorem cost_real (c : Code) (m d : ℕ) :
    (cost c m d : ℝ) = 18 * (c.pole:ℝ) * (d:ℝ) +
    ∑ r ∈ Icc 2 m, (digitSize c m r : ℝ) * (weight d r : ℝ) := by
  change ((18 * (c.pole:ℚ) * (d:ℚ) +
    ∑ r ∈ Icc 2 m, digitSize c m r * weight d r : ℚ) : ℝ) = _
  push_cast
  <;> rfl

theorem full_raw (c : Code) (v : Fin m → ℚ) (d b : ℕ) (hm : 1 ≤ m)
    (hd : 1 ≤ d) (hc : cap c m d ≤ b) :
    -(V v ^ 2 / (8 * (m:ℝ)^2)) ≤ F v (raw (atBias c b) m) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  let L : ℚ := cost c m d
  have hcap : (cap c m d:ℚ) ≤ (b:ℚ) := by exact_mod_cast hc
  have capq : 2 * L + 4 * ((m:ℚ) * L)^2 / (4:ℚ)^d ≤ (b:ℚ) :=
    (Nat.le_ceil (2 * L + 4 * ((m:ℚ) * L)^2 / (4:ℚ)^d)).trans hcap
  have capr : 2 * (cost c m d : ℝ) + 4 * ((m:ℝ) * (cost c m d : ℝ))^2 /
      (4:ℝ)^d ≤ (b:ℝ) := by
    have hreal := (Rat.cast_le (K := ℝ)).mpr capq
    push_cast at hreal
    exact hreal
  have budget := full_budget m d b (cost c m d : ℝ) (S v) (V v) hm' capr
  have estimate := raw_lower v (atBias c b) (18 * (d:ℝ) * A v d)
    (fun r => (weight d r : ℝ) * A v d)
    (full_pole v d hd) (fun r hr => full_term v d hd r (mem_Icc.mp hr).1)
  refine budget.trans (le_trans (le_of_eq ?_) estimate)
  change (b:ℝ) * (S v ^ 2 / 2) - (cost c m d : ℝ) * A v d =
    (b:ℝ) * (W v / 2) - (c.pole:ℝ) * (18 * (d:ℝ) * A v d) -
      ∑ r ∈ Icc 2 m, (digitSize c m r : ℝ) * ((weight d r : ℝ) * A v d)
  rw [S_sq, cost_real, add_mul, Finset.sum_mul]
  simp only [mul_assoc]
  ring

end URHStrong.Moments
end
