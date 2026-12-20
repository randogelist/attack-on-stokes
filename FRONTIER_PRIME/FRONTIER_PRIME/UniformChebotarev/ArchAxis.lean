import FRONTIER_PRIME.UniformChebotarev.PoissonSum

/-! Bound the pole and archimedean terms at the even positive integers. -/

namespace FrontierPrime.UC
set_option autoImplicit false

noncomputable def axis (r c j : ℕ) (δ : ℝ) : ℝ :=
  1 / (2 * (j : ℝ)) + 1 / (2 * (j : ℝ) - 1) + δ / 2 +
    (r : ℝ) / 2 * ((harmonic (j - 1) : ℝ) - Real.eulerMascheroniConstant - Real.log Real.pi) +
    (c : ℝ) * ((harmonic (2 * j - 1) : ℝ) - Real.eulerMascheroniConstant -
      Real.log (2 * Real.pi))

private theorem axis_harmonic_le {k v : ℕ} (hv : 2 ≤ v) (hk : k ≤ 2 * v) :
    (harmonic k : ℝ) ≤ 2 * Real.log (2 * (v : ℝ)) := by
  have hmono : (harmonic k : ℝ) ≤ (harmonic (2 * v) : ℝ) := by
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)
    intro i hi
    exact Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hk)
  have hh := harmonic_le_one_add_log (2 * v)
  rw [Nat.cast_mul, Nat.cast_ofNat] at hh
  exact hmono.trans (hh.trans (by linarith [log_scale hv]))

theorem axis_le {r c D j v : ℕ} {δ : ℝ} (hr : r + 2 * c = D) (hd : 1 ≤ D)
    (hv : 2 ≤ v) (hj : 1 ≤ j) (hjv : j ≤ v) (hδ : 0 ≤ δ) :
    axis r c j δ ≤ 4 * (δ + (D : ℝ) * Real.log (2 * (v : ℝ))) := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hp : 1 / (2 * (j : ℝ)) ≤ 1 := by
    apply (div_le_iff₀ (by linarith : 0 < 2 * (j : ℝ))).mpr
    linarith
  have hp' : 1 / (2 * (j : ℝ) - 1) ≤ 1 := by
    apply (div_le_iff₀ (by linarith : 0 < 2 * (j : ℝ) - 1)).mpr
    linarith
  have hγ : 0 ≤ Real.eulerMascheroniConstant := by
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hπ : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hπ' : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hreal : (harmonic (j - 1) : ℝ) - Real.eulerMascheroniConstant - Real.log Real.pi ≤
      2 * Real.log (2 * (v : ℝ)) := by
    linarith only [hγ, hπ, axis_harmonic_le (k := j - 1) hv (by omega)]
  have hcomplex : (harmonic (2 * j - 1) : ℝ) - Real.eulerMascheroniConstant -
      Real.log (2 * Real.pi) ≤ 2 * Real.log (2 * (v : ℝ)) := by
    linarith only [hγ, hπ', axis_harmonic_le (k := 2 * j - 1) hv (by omega)]
  have hr' : (r : ℝ) + 2 * (c : ℝ) = D := by exact_mod_cast hr
  have hD : 1 ≤ (D : ℝ) * Real.log (2 * (v : ℝ)) := by
    have hd' : (1 : ℝ) ≤ D := by exact_mod_cast hd
    have hl := log_scale hv
    have hl0 : 0 ≤ Real.log (2 * (v : ℝ)) := by linarith
    linarith only [hl, mul_le_mul_of_nonneg_right hd' hl0]
  unfold axis
  calc
    _ ≤ 1 + 1 + δ / 2 + (r : ℝ) / 2 * (2 * Real.log (2 * (v : ℝ))) +
          (c : ℝ) * (2 * Real.log (2 * (v : ℝ))) :=
      add_le_add (add_le_add (add_le_add (add_le_add hp hp') le_rfl)
        (mul_le_mul_of_nonneg_left hreal (by positivity : 0 ≤ (r : ℝ) / 2)))
        (mul_le_mul_of_nonneg_left hcomplex (Nat.cast_nonneg c))
    _ = 2 + δ / 2 + ((r : ℝ) + 2 * (c : ℝ)) * Real.log (2 * (v : ℝ)) := by ring
    _ ≤ _ := by rw [hr']; linarith only [hD, hδ]

end FrontierPrime.UC
