import RiemannWetzel.Spine.Reference

/-!
BX01. Real growth with a linear error. The gamma recurrence and monotonicity
on [2,∞) suffice. No complex Stirling estimate is required.
-/
noncomputable section
namespace RiemannWetzel
open Filter Set
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 2500000

private theorem gamma_step (x : ℝ) (hx : 2 ≤ x)
    (ih : x * Real.log x - 3*x ≤ Real.log (Real.Gamma x) ∧
      Real.log (Real.Gamma x) ≤ x * Real.log x) :
    (x+1) * Real.log (x+1) - 3*(x+1) ≤ Real.log (Real.Gamma (x+1)) ∧
      Real.log (Real.Gamma (x+1)) ≤ (x+1) * Real.log (x+1) := by
  have hp : 0 < x := by linarith
  have h₁ := Real.log_le_log hp (show x ≤ x + 1 by linarith)
  have h₂ : x * (Real.log (x+1) - Real.log x) ≤ 1 := by
    have hu := Real.log_le_sub_one_of_pos (div_pos (show 0 < x + 1 by linarith) hp)
    rw [Real.log_div (by linarith) hp.ne'] at hu
    have hdiv : (x+1)/x-1 = 1/x := by field_simp <;> ring
    rw [hdiv] at hu
    rw [mul_comm]
    exact (le_div_iff₀ hp).mp hu
  have h₃ : (x+1) * (Real.log (x+1) - Real.log x) ≤ 2 := by
    have h₄ := mul_le_mul_of_nonneg_right (show x+1 ≤ 2*x by linarith) (sub_nonneg.mpr h₁)
    linarith
  have h₅ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ x + 1 by linarith)
  rw [Real.Gamma_add_one hp.ne', Real.log_mul hp.ne' (Real.Gamma_pos_of_pos hp).ne']
  constructor <;> linarith [ih.1, ih.2]

theorem gamma_log_bounds {x : ℝ} (hx : 2 ≤ x) :
    x * Real.log x - 3*x ≤ Real.log (Real.Gamma x) ∧
      Real.log (Real.Gamma x) ≤ x * Real.log x := by
  have base (y : ℝ) (hy : 2 ≤ y) (hy' : y ≤ 3) :
      y * Real.log y - 3*y ≤ Real.log (Real.Gamma y) ∧
        Real.log (Real.Gamma y) ≤ y * Real.log y := by
    have hpos : 0 < y := by linarith
    have htwo : (2 : ℝ) ∈ Ici 2 := Set.mem_Ici.mpr (le_refl (2 : ℝ))
    have hyI : y ∈ Ici 2 := Set.mem_Ici.mpr hy
    have hthree : (3 : ℝ) ∈ Ici 2 := Set.mem_Ici.mpr (hy.trans hy')
    have hlo := Real.Gamma_strictMonoOn_Ici.monotoneOn htwo hyI hy
    have hhi := Real.Gamma_strictMonoOn_Ici.monotoneOn hyI hthree hy'
    have h3 : Real.Gamma 3 = 2 := by
      rw [show (3 : ℝ) = 2+1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_two,
        mul_one]
    rw [Real.Gamma_two] at hlo
    rw [h3] at hhi
    have hu := Real.log_le_log (Real.Gamma_pos_of_pos hpos) (hhi.trans hy)
    have hl := Real.log_nonneg hlo
    have hh := Real.log_le_sub_one_of_pos hpos
    exact ⟨by nlinarith, hu.trans (le_mul_of_one_le_left
      (Real.log_nonneg (by linarith)) (by linarith))⟩
  let m := ⌊x-2⌋₊
  let y := x - (m : ℝ)
  have hy : 2 ≤ y := by
    unfold y m
    linarith [Nat.floor_le (show 0 ≤ x-2 by linarith)]
  have hy' : y ≤ 3 := by
    unfold y m
    linarith [Nat.lt_floor_add_one (x-2)]
  have ind (n : ℕ) :
      (y+n) * Real.log (y+n) - 3*(y+n) ≤ Real.log (Real.Gamma (y+n)) ∧
        Real.log (Real.Gamma (y+n)) ≤ (y+n) * Real.log (y+n) := by
    induction n with
    | zero => simpa using base y hy hy'
    | succ n ih =>
      have hn : 2 ≤ y + n := hy.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
      simpa only [Nat.cast_succ, ← add_assoc] using gamma_step (y+n) hn ih
  simpa only [y, sub_add_cancel] using ind m

private def zReal (s : ℝ) : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ s

private theorem zReal_bounds {s : ℝ} (hs : 2 ≤ s) : 1 ≤ zReal s ∧ zReal s ≤ zReal 2 := by
  have hsum : Summable (fun n : ℕ => 1 / (n : ℝ)^s) :=
    Real.summable_one_div_nat_rpow.mpr (by linarith)
  constructor
  · have hh := hsum.le_tsum 1 (fun _ _ => by positivity)
    simpa [zReal] using hh
  · refine hsum.tsum_le_tsum ?_ (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 2))
    intro n
    by_cases hn : n = 0
    · simp [hn,Real.zero_rpow (show s ≠ 0 by linarith)]
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    exact one_div_le_one_div_of_le (by positivity) (Real.rpow_le_rpow_of_exponent_le hn' hs)

private theorem xi_ray_formula {s : ℝ} (hs : 2 ≤ s) :
    (xi (s : ℂ)).re = s * (s - 1) / 2 *
      ((Real.pi ^ (-s / 2) * Real.Gamma (s / 2)) * zReal s) := by
  have hp : 1 < (s : ℂ).re := by rw [Complex.ofReal_re]; linarith
  have hn : (s : ℂ) ≠ 1 := by intro h; rw [h, Complex.one_re] at hp; linarith
  have hz : riemannZeta (s : ℂ) = (zReal s : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hp, zReal, Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (Nat.cast_nonneg _),
      Complex.ofReal_natCast]
  rw [xi_eq_gamma_zeta (zero_lt_one.trans hp) hn, Complex.Gammaℝ_def, hz]
  have hid : (s : ℂ) * ((s : ℂ) - 1) / 2 *
      (((Real.pi : ℂ) ^ (-(s : ℂ) / 2) * Complex.Gamma ((s : ℂ) / 2)) * (zReal s : ℂ)) =
      ((s * (s - 1) / 2 * ((Real.pi ^ (-s / 2) * Real.Gamma (s / 2)) * zReal s) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_cpow Real.pi_pos.le,
      ← Complex.Gamma_ofReal]
  rw [hid, Complex.ofReal_re]

private theorem xi_log_ray {s : ℝ} (hs : 2 ≤ s) :
    Real.log (xi (s : ℂ)).re = Real.log s + Real.log (s-1) - Real.log 2 +
      ((-s/2) * Real.log Real.pi + Real.log (Real.Gamma (s/2)) + Real.log (zReal s)) := by
  have hp : 0 < s := by linarith
  have hm : 0 < s-1 := by linarith
  have hz : 0 < zReal s := zero_lt_one.trans_le (zReal_bounds hs).1
  have hg := Real.Gamma_pos_of_pos (show 0 < s/2 by positivity)
  have hpi := Real.pi_pos
  rw [xi_ray_formula hs, Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) (by norm_num), Real.log_mul hp.ne' hm.ne',
    Real.log_mul (by positivity) hz.ne', Real.log_mul (by positivity) hg.ne',
    Real.log_rpow hpi]

theorem xi_ray_growth : XiRayGrowth := by
  have hπ := Real.log_nonneg (show 1 ≤ Real.pi by linarith [Real.pi_gt_three])
  have hz₂ := Real.log_nonneg (zReal_bounds (le_refl 2)).1
  refine ⟨10 + Real.log Real.pi + Real.log (zReal 2), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with r hr
  let s := 1/2 + r
  let x := s / 2
  have hs : 2 ≤ s := by unfold s; linarith
  have hx : 2 ≤ x := by unfold x s; linarith
  have hx₀ : 0 < x := by linarith
  have hr₀ : 0 < r := by linarith
  have hx₁ : r/2 ≤ x := by unfold x s; linarith
  have hx₂ : x ≤ r := by unfold x s; linarith
  have hlog := Real.log_le_log (show 0 < r/2 by positivity) hx₁
  rw [Real.log_div hr₀.ne' (by norm_num)] at hlog
  have h₂ : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have he : x = r / 2 + 1 / 4 := by unfold x s; ring
  have hlow : r / 2 * Real.log r - r ≤ x * Real.log x := by
    have h₁ := mul_le_mul_of_nonneg_left
      (show Real.log r - 1 ≤ Real.log x by linarith) (show 0 ≤ r/2 by positivity)
    have h₃ := mul_le_mul_of_nonneg_right hx₁ (Real.log_nonneg (show 1 ≤ x by linarith))
    linarith
  have hhigh : x * Real.log x ≤ r / 2 * Real.log r + r := by
    have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_log hx₀ hx₂) hx₀.le
    rw [he] at h₁ ⊢
    linarith [Real.log_le_sub_one_of_pos hr₀]
  obtain ⟨hgl,hgu⟩ := gamma_log_bounds hx
  obtain ⟨hzl,hzu⟩ := zReal_bounds hs
  have hs₀ := Real.log_nonneg (show 1 ≤ s by linarith)
  have hs₁ := Real.log_nonneg (show 1 ≤ s-1 by linarith)
  have hz₀ := Real.log_nonneg hzl
  have hz₁ := (Real.log_le_log (zero_lt_one.trans_le hzl) hzu).trans
    (le_mul_of_one_le_right hz₂ (show 1 ≤ r by linarith))
  have hs₂ := Real.log_le_sub_one_of_pos (show 0 < s by linarith)
  have hs₃ := Real.log_le_sub_one_of_pos (show 0 < s-1 by linarith)
  have hπ₁ := mul_le_mul_of_nonneg_right hx₂ hπ
  have hπ₂ := mul_nonneg hx₀.le hπ
  have hπ₃ := mul_nonneg hr₀.le hπ
  have hz₃ := mul_nonneg hr₀.le hz₂
  have hs₄ : s = 1/2+r := rfl
  change |Real.log (xi (s : ℂ)).re - r / 2 * Real.log r| ≤ _
  rw [xi_log_ray hs, neg_div, neg_mul]
  change |Real.log s + Real.log (s-1) - Real.log 2 +
    (-(x * Real.log Real.pi) + Real.log (Real.Gamma x) + Real.log (zReal s)) -
    r / 2 * Real.log r| ≤ _
  exact abs_le.mpr ⟨by linarith, by linarith [Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]⟩

end RiemannWetzel
end
