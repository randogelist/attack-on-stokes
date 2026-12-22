import URHConditional.Spine.S01.SignStarts.Spine.Core

/-!
The pole row is the integral of a polynomial family of samples.
Use the power envelope below 1/L and the inverse-square envelope above it.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

namespace URHConditional.S01Core.SignStarts
open MeasureTheory
open scoped Interval

namespace PoleAux

variable {m : ℕ}

def powers (i : ℕ) (t : ℝ) : ℝ := 2 * t^(9+2*i)

def integrand (w : Fin m → ℤ) (t : ℝ) : ℝ :=
  formR (fun i => powers i t) w

theorem continuous_integrand (w : Fin m → ℤ) : Continuous (integrand w) := by
  unfold integrand formR powers
  fun_prop

theorem unit_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) :
    (∫ t in (0:ℝ)..1, ∑ i ∈ s, f i t) =
      ∑ i ∈ s, ∫ t in (0:ℝ)..1, f i t :=
  intervalIntegral.integral_finsetSum (f := f)
    (fun i _ => (hf i).intervalIntegrable _ _)

theorem power_int (i : ℕ) :
    (∫ t in (0:ℝ)..1, powers i t) = poleRow i := by
  have unit_pow (r : ℕ) :
      (∫ t in (0:ℝ)..1, t^r) = 1 / ((r : ℝ) + 1) := by
    rw [integral_pow]
    simp
  unfold powers poleRow
  rw [intervalIntegral.integral_const_mul, unit_pow]
  push_cast
  have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg _
  field_simp <;> ring

theorem pole_int (w : Fin m → ℤ) :
    formR poleRow w = ∫ t in (0:ℝ)..1, integrand w t := by
  let f (i j : Fin m) (t : ℝ) :=
    (w i : ℝ) * ((powers i.val t + powers j.val t) /
      (11 + (i.val : ℝ) + (j.val : ℝ))) * (w j : ℝ)
  have hc (i : ℕ) : Continuous (powers i) := by unfold powers; fun_prop
  have hf (i j : Fin m) : Continuous (f i j) := by unfold f powers; fun_prop
  change formR poleRow w = ∫ t in (0:ℝ)..1, ∑ i : Fin m, ∑ j : Fin m, f i j t
  rw [unit_sum Finset.univ (fun i t => ∑ j : Fin m, f i j t)
    (fun i => continuous_finsetSum _ (fun j _ => hf i j))]
  unfold formR
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [unit_sum Finset.univ (f i) (hf i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [f, div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const,
    intervalIntegral.integral_add ((hc i.val).intervalIntegrable _ _)
      ((hc j.val).intervalIntegrable _ _),
    power_int, power_int]

theorem low (w : Fin m → ℤ) (k : ℕ) (hk : 2 ≤ k) (C L : ℝ)
    (hL : 0 < L) (ha : L⁻¹ ≤ 1)
    (bound : ∀ t : ℝ, 0 < t → t ≤ 1 →
      |integrand w t| ≤ (2 * C * t^(k-2)) * mass w) :
    |∫ t in (0:ℝ)..L⁻¹, integrand w t| ≤
      2 * C / (((k : ℝ)-1)*L^(k-1)) * mass w := by
  have hp : (0 : ℝ) ≤ L⁻¹ := (inv_pos.mpr hL).le
  have hpow (r : ℕ) :
      (∫ t in (0:ℝ)..L⁻¹, t^r) = (L⁻¹)^(r+1) / ((r : ℝ)+1) := by
    rw [integral_pow]
    simp
  have hsub : ((k-2 : ℕ) : ℝ) + 1 = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk]
    norm_num <;> ring
  have he : k-2+1 = k-1 := by omega
  calc
    _ ≤ ∫ t in (0:ℝ)..L⁻¹, |integrand w t| :=
      intervalIntegral.abs_integral_le_integral_abs hp
    _ ≤ ∫ t in (0:ℝ)..L⁻¹, (2 * C * mass w) * t^(k-2) := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo hp
        ((continuous_integrand w).abs.intervalIntegrable _ _)
        ((show Continuous (fun t : ℝ => (2 * C * mass w) * t^(k-2)) by
          fun_prop).intervalIntegrable _ _) ?_
      intro t ht
      exact (bound t ht.1 (ht.2.le.trans ha)).trans_eq (by ring)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, hpow, he, hsub, inv_pow]
      have kp : 0 < (k : ℝ) - 1 := by
        linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk]
      field_simp <;> ring

theorem high (w : Fin m → ℤ) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (bound : ∀ t : ℝ, 0 < t → t ≤ 1 →
      |integrand w t| ≤ 2 / t^2 * mass w) :
    |∫ t in a..1, integrand w t| ≤ 2 * (a⁻¹-1) * mass w := by
  have hz : (0 : ℝ) ∉ Set.uIcc a 1 := by
    rw [Set.uIcc_of_le ha1]
    exact fun h => (not_le_of_gt ha) h.1
  have hc : ContinuousOn (fun t : ℝ => (2 * mass w) * t^(-2:ℤ)) (Set.uIcc a 1) := by
    have hne : ∀ t ∈ Set.uIcc a 1, t ≠ (0:ℝ) := by
      intro t ht he
      subst t
      exact hz ht
    exact continuousOn_const.mul
      (continuousOn_id.zpow₀ (-2 : ℤ) (fun t ht => Or.inl (hne t ht)))
  calc
    _ ≤ ∫ t in a..1, |integrand w t| :=
      intervalIntegral.abs_integral_le_integral_abs ha1
    _ ≤ ∫ t in a..1, (2 * mass w) * t^(-2:ℤ) := by
      apply intervalIntegral.integral_mono_on ha1
        ((continuous_integrand w).abs.intervalIntegrable _ _) hc.intervalIntegrable
      intro t ht
      refine (bound t (ha.trans_le ht.1) ht.2).trans_eq ?_
      rw [zpow_neg, zpow_ofNat]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        integral_zpow (n := -2) (Or.inr ⟨by norm_num, hz⟩)]
      norm_num <;> ring

end PoleAux

/-- The upper bound on the pole contribution with the same normalization
as the original quadratic form. -/
theorem pole_bound {m : ℕ} (w : Fin m → ℤ) (k : ℕ) (hk : 2 ≤ k)
    (C L : ℝ) (hL : 1 ≤ L)
    (envelope : ∀ t : ℝ, 0 < t → t ≤ 1 →
      |formR (fun i => 2 * t^(9+2*i)) w| ≤ 2 / t^2 * mass w ∧
      |formR (fun i => 2 * t^(9+2*i)) w| ≤ (2 * C * t^(k-2)) * mass w) :
    |formR poleRow w| ≤
      (2*(L-1) + 2*C / (((k:ℝ)-1)*L^(k-1))) * mass w := by
  have hp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have ha : L⁻¹ ≤ 1 := by
    rw [← one_div, div_le_iff₀ hp, one_mul]
    exact hL
  have hf := PoleAux.continuous_integrand w
  have lo := PoleAux.low w k hk C L hp ha (fun t ht hu => (envelope t ht hu).2)
  have hi := PoleAux.high w L⁻¹ (inv_pos.mpr hp) ha
    (fun t ht hu => (envelope t ht hu).1)
  rw [inv_inv] at hi
  rw [PoleAux.pole_int, ← intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable 0 L⁻¹) (hf.intervalIntegrable L⁻¹ 1)]
  exact ((abs_add_le _ _).trans (add_le_add lo hi)).trans_eq (by ring)

end URHConditional.S01Core.SignStarts
end

#print axioms URHConditional.S01Core.SignStarts.pole_bound
