import RHRedWeakPNT.M40.Exchange
import RHRedWeakPNT.M40.Bounds

/-! Compact moments of the actual level zeros, retaining the analytic
multiplicity on each pair of a character and a zero. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace GPArithmetic.M40.BridgeDraft
open GPArithmetic.M149 GPArithmetic.M40.RR

variable {q : ℕ} [NeZero q]

def stripWave (z : StripZero q) (x : ℝ) : ℝ :=
  (GPArithmetic.M149.multiplicity z : ℝ) * wave (zeroLocation z).im x

theorem stripWave_bound (hg : DirichletLZerosOnLine) (z : StripZero q) (x : ℝ)
    (hx : x ∈ Set.Icc (0:ℝ) 1) : ‖stripWave z x‖ ≤ hadamardWeight z := by
  let t := (zeroLocation z).im
  have hw : hadamardWeight z = (GPArithmetic.M149.multiplicity z : ℝ) * weight t := by
    unfold hadamardWeight weight t
    rw [poisson_eq, ← on_line hg]
    norm_num
  have hx1 : x * Real.sqrt x ≤ 1 :=
    mul_le_one₀ hx.2 (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hx.2)
  rw [hw, stripWave, norm_mul, Real.norm_eq_abs, Nat.abs_cast]
  refine mul_le_mul_of_nonneg_left ((wave_le t hx.1).trans ?_) (Nat.cast_nonneg _)
  exact mul_le_of_le_one_left (by unfold weight poisson; norm_num <;> positivity) hx1

theorem stripWave_eq (hg : DirichletLZerosOnLine) (z : StripZero q) {x : ℝ}
    (hx : 0 ≤ x) : stripWave z x = x^3 * zeroTerm x⁻¹ z := by
  rcases hx.eq_or_lt with h | h
  · subst x
    have hu : (2 : ℂ) - line (zeroLocation z).im ≠ 0 := by
      intro he
      have hh := congrArg Complex.re he
      norm_num [line] at hh
    simp [stripWave, wave, Complex.zero_cpow hu]
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  have he : (x : ℂ) ^ (2 - zeroLocation z) =
      ((x^3 : ℝ) : ℂ) * ((x⁻¹ : ℝ) : ℂ) ^ (zeroLocation z + 1) := by
    rw [show (2 : ℂ) - zeroLocation z = ((3:ℕ) : ℂ) - (zeroLocation z + 1) by push_cast; ring,
      Complex.cpow_sub _ _ hx0, Complex.cpow_natCast, Complex.ofReal_pow, Complex.ofReal_inv,
      Complex.inv_cpow_ofReal_nonneg hx, div_eq_mul_inv]
  rw [stripWave, wave, ← on_line hg, he, mul_div_assoc, Complex.re_ofReal_mul, zeroTerm]
  ring

theorem stripWave_moment (hg : DirichletLZerosOnLine) (z : StripZero q) (n : ℕ) :
    let s : ℝ := shift (n+1)
    moment (stripWave z) (2*n+1) =
      pole (shift (n+1)) z / (s*(s+1)) + pole 1 z / s - pole 2 z / (s+1) := by
  intro s
  have h : moment (stripWave z) (2*n+1) =
      (GPArithmetic.M149.multiplicity z : ℝ) * moment (wave (zeroLocation z).im) (2*n+1) := by
    unfold moment
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp [stripWave]
    ring
  have hs : ((2*n+1:ℕ) : ℝ) + 3 = s := by unfold s shift; push_cast; ring
  rw [h, moment_wave, hs, sample, pole_line hg, pole_line hg, pole_line hg]
  simp only [Nat.cast_one, Nat.cast_ofNat, s]
  ring

theorem spectral_profile (hg : DirichletLZerosOnLine) (hl : LevelSamples)
    (q : ℕ) [NeZero q] [Countable (StripZero q)] (hq : 2 ≤ q) :
    ContinuousOn (Zprof q) (Set.Icc 0 1) ∧
    ∀ n : ℕ, let s : ℝ := shift (n+1)
             moment (Zprof q) (2*n+1) =
               (arch q (n+1) - primeSeries q (shift (n+1))) / (s*(s+1)) +
               u q / s - (W q / 2) / (s+1) := by
  let f := fun x => ∑' z : StripZero q, stripWave z x
  have he : Set.EqOn (Zprof q) f (Set.Icc 0 1) := by
    intro x hx
    unfold Zprof f
    rw [← tsum_mul_left]
    exact tsum_congr fun z => (stripWave_eq hg z hx.1).symm
  obtain ⟨hc, hm⟩ := profile_sum (stripWave (q := q)) hadamardWeight
    (fun z => (continuous_const.mul (wave_continuous (zeroLocation z).im)).continuousOn)
    ((hadamard_of_samples hl q hq).summable) (stripWave_bound hg)
  refine ⟨hc.congr he, ?_⟩
  intro n s
  have hm' : moment (Zprof q) (2*n+1) = moment f (2*n+1) := by
    unfold moment
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    exact congrArg (fun y : ℝ => x^(2*n+1) * y) (he hx)
  rw [hm']
  have hu : HasSum (pole (q := q) 1) (u q) := (u_summable hg hl hq).hasSum
  have hsum := (((hl q hq (n+1)).div_const (s*(s+1))).add (hu.div_const s)).sub
    ((two_sum hl hq).div_const (s+1))
  apply (hm (2*n+1)).unique
  exact hsum.congr_fun (fun z => stripWave_moment hg z n)

#print axioms spectral_profile

end GPArithmetic.M40.BridgeDraft
end
