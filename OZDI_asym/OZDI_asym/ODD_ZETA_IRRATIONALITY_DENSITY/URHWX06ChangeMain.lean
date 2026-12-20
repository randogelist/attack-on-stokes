import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06PolarImage
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Cells

/-!
# WX-06. Changing the subtraction in the two readings

An eventual O(1/n) change of the increments has absolutely summable
effect after either inverse probe. Finite exceptions are harmless.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open Filter

def CloseSteps (E H : ℕ → ℂ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
    ‖(E (n+1) - E n) - (H (n+1) - H n)‖ ≤ K / ((n:ℝ)+1)

private theorem small_damped_change {u v : ℕ → ℝ} (h : Small (damped v))
    (hs : Summable (fun n => u (n+1) - v (n+1))) : Small (damped u) := by
  have hh : Small (fun X => ∑ n ∈ Finset.range X, (u (n+1) - v (n+1))) :=
    Small.of_limit hs.hasSum.tendsto_sum_nat
  apply small_damped_of_prefix
  have he : prefixSum u = fun X =>
      (∑ n ∈ Finset.range X, (u (n+1) - v (n+1))) + prefixSum v X := by
    funext X
    rw [Finset.sum_sub_distrib]
    unfold prefixSum
    rw [sub_add_cancel]
  rw [he]
  exact hh.add (small_prefix_of_damped h)

private theorem weight_change {u v : ℕ → ℝ} {w : ℝ → ℝ} {K : ℝ}
    (hw : ∀ y, 6 ≤ y → |w y| ≤ 1) (hk : 0 ≤ K)
    (he : ∀ᶠ n : ℕ in atTop,
      |(u (n+1) - u n) - (v (n+1) - v n)| ≤ K / ((n:ℝ)+1))
    (hs : Small (damped (probeTerm w v))) : Small (damped (probeTerm w u)) := by
  apply small_damped_change hs
  have hc : Summable cellMajorant :=
    (Real.summable_one_div_nat_add_rpow 1 (3/2)).mpr (by norm_num)
  refine Summable.of_norm_bounded_eventually_nat (hc.mul_left K) ?_
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => Real.log ((n:ℝ)+1)) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      Real.tendsto_log_atTop.comp (hcast.comp (tendsto_add_atTop_nat 1))
  filter_upwards [he, ht.eventually_ge_atTop 6] with n hn hl
  have hx : 0 < (n:ℝ)+1 := by positivity
  have hsqrt := Real.sqrt_pos.mpr hx
  simp only [Real.norm_eq_abs, probeTerm, Nat.add_sub_cancel, inverseProbe,
    Nat.cast_add, Nat.cast_one, if_pos hl]
  have ratio (a b c : ℝ) : a / (b/c) = a * c / b := by
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, mul_assoc]
  rw [← sub_div, ratio, abs_div, abs_mul, abs_of_pos hsqrt]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul hn (hw _ hl) (abs_nonneg _) (div_nonneg hk hx.le)) hsqrt.le).trans_eq ?_
  unfold cellMajorant
  rw [abs_of_pos hx, Real.sqrt_eq_rpow,
    show (3/2 : ℝ) = 1 + 1/2 by ring, Real.rpow_add hx, Real.rpow_one]
  simp only [div_eq_mul_inv, mul_inv_rev] <;> ring

theorem TwoReadings.of_components {E : ℕ → ℂ}
    (he : Small (evenReading E)) (ho : Small (oddReading E)) : TwoReadings E := by
  constructor
  · have eq : plusReading E = fun X => evenReading E X + (1/2 : ℝ) * oddReading E X := by
      funext X
      unfold plusReading
      ring
    rw [eq]
    exact he.add (ho.scale (1/2))
  · have eq : minusReading E = fun X => evenReading E X + (-1/2 : ℝ) * oddReading E X := by
      funext X
      unfold minusReading
      ring
    rw [eq]
    exact he.add (ho.scale (-1/2))

theorem TwoReadings.change_main {E H : ℕ → ℂ} (h : TwoReadings H)
    (close : CloseSteps E H) : TwoReadings E := by
  obtain ⟨K, hk, step⟩ := close
  obtain ⟨he, ho⟩ := small_components h.1 h.2
  apply TwoReadings.of_components
  · unfold evenReading at he ⊢
    refine weight_change ?_ hk ?_ he
    · intro y hy
      rw [abs_of_pos (probeEven_pos hy)]
      refine (probeEven_bounds hy).2.trans ?_
      have h4 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6) hy 4
      have hy0 : 0 < y := by linarith
      exact (div_le_iff₀ (pow_pos hy0 4)).mpr (by linarith)
    · filter_upwards [step] with n hn
      simpa only [Complex.sub_re] using (Complex.abs_re_le_norm _).trans hn
  · unfold oddReading at ho ⊢
    refine weight_change ?_ hk ?_ ho
    · intro y hy
      rw [abs_of_pos (probeOdd_pos hy)]
      refine (probeOdd_bounds hy).2.trans ?_
      have h5 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6) hy 5
      have hy0 : 0 < y := by linarith
      exact (div_le_iff₀ (pow_pos hy0 5)).mpr (by linarith)
    · filter_upwards [step] with n hn
      simpa only [Complex.sub_im] using (Complex.abs_im_le_norm _).trans hn

end Secondgen.Admission.OddURH.WX06

end
