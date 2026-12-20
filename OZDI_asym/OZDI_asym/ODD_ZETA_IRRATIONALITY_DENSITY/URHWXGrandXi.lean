import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandArithmetic
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandZeta
import RiemannHypothesis.Xi.EntireXiMellinGrowth

/-!
# WX-04 for the literal nontrivial zeta zeros

The theta estimate bounds the xi pullback on circles centered at I/2.
A rotation carries the distance to that center to the modulus of s.
The maximum principle and a fixed dyadic shift give the circle growth
needed by the WX-04 construction. Identification with any selected
family index is separate.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandReadout

namespace Xi

open Filter Metric MeasureTheory LanglandsAssembly OverflowResidueRH

private theorem rate (n : ℕ) : ((n : ℝ) + 2) * 2^n ≤ 2 * 3^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ, pow_succ]
    linarith only [ih, mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
      (by positivity : 0 ≤ (2 : ℝ)^n)]

private theorem in_disk (J : EntireXiPullbackDyadicBoundaryGrowthData)
    (m : ℕ) (hm : J.lower ≤ m) (s : ℂ) (hs : ‖s‖ ≤ entireXiPullbackJensenOuterRadius m) :
    ‖entireRiemannXi s‖ ≤ Real.exp (2 * J.A * 3^m + J.A₀) := by
  let z := entireXiPullbackJensenCenter - Complex.I * s
  have hsub : z - entireXiPullbackJensenCenter = -(Complex.I*s) := by
    unfold z
    ring
  have hz : z ∈ closedBall entireXiPullbackJensenCenter (entireXiPullbackJensenOuterRadius m) := by
    rw [mem_closedBall_iff_norm, hsub, norm_neg, norm_mul, Complex.norm_I, one_mul]
    exact hs
  have he : EntireXiPullback z = entireRiemannXi s := by
    unfold EntireXiPullback
    apply congrArg entireRiemannXi
    change 1/2 + Complex.I * (Complex.I / 2 - Complex.I * s) = s
    calc
      _ = 1/2 + Complex.I^2 / 2 - Complex.I^2 * s := by ring
      _ = s := by rw [Complex.I_sq]; ring
  have hr : 0 < entireXiPullbackJensenOuterRadius m := by
    unfold entireXiPullbackJensenOuterRadius entireXiPullbackJensenInnerRadius
    positivity
  rw [← he]
  refine (Disk.bound hr EntireXiPullback_differentiable.differentiableOn
    (J.boundary_norm_le m hm) z hz).trans (Real.exp_le_exp.mpr ?_)
  have ha : ((m : ℝ) + 1) * 2^m ≤ 2 * 3^m :=
    (mul_le_mul_of_nonneg_right (by linarith : (m : ℝ) + 1 ≤ (m : ℝ) + 2)
      (by positivity : 0 ≤ (2 : ℝ)^m)).trans (rate m)
  rw [Nat.cast_add, Nat.cast_one]
  linarith only [mul_le_mul_of_nonneg_left ha J.A_nonneg]

private theorem large_disk (n k : ℕ) (hk : 3 ≤ k)
    {w : ℂ} (hw : w ∈ sphere (0 : ℂ) (2 * circleRadius n)) :
    ‖3+w‖ ≤ entireXiPullbackJensenOuterRadius (n+k) := by
  have hw' : ‖w‖ = 2 * circleRadius n := by
    simpa only [sub_zero] using mem_sphere_iff_norm.mp hw
  have hp : (2 : ℝ)^3 ≤ 2^k := pow_le_pow_right₀ (by norm_num) hk
  refine (norm_add_le (3 : ℂ) w).trans ?_
  rw [Complex.norm_ofNat, hw', circleRadius, entireXiPullbackJensenOuterRadius,
    entireXiPullbackJensenInnerRadius, pow_add]
  linarith only [one_le_pow₀ (n := n) (by norm_num : (1 : ℝ) ≤ 2),
    mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (2 : ℝ)^n)]

theorem growth : object.completion.Growth := by
  let J := entireXiPullbackThetaDyadicBoundaryGrowthData
  let k := J.lower + 3
  let B := ‖object.value 3‖⁻¹
  have hB : 0 ≤ B := inv_nonneg.mpr (norm_nonneg _)
  have he : B ≤ Real.exp B := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have ha := J.A_nonneg
  have ha₀ := J.A₀_nonneg
  refine ⟨2 * J.A * (3 : ℝ)^k + (J.A₀ + B), 3, by positivity, by norm_num, by norm_num, ?_⟩
  intro n w hw
  have hk : 3 ≤ k := by unfold k; omega
  have hm : J.lower ≤ n + k := by unfold k; omega
  have hb := in_disk J (n+k) hm (3+w) (large_disk n k hk hw)
  rw [object.shifted_value, norm_div, div_eq_mul_inv]
  refine (mul_le_mul hb he hB (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, pow_add]
  apply Real.exp_le_exp.mpr
  have h := le_mul_of_one_le_right (add_nonneg ha₀ hB)
    (one_le_pow₀ (n := n) (by norm_num : (1 : ℝ) ≤ 3))
  linarith only [h]

theorem expansion : object.completion.FullExpansion :=
  (object.localEuler.readings_of_growth growth).1

def readout : AxisReadout IsMathlibNontrivialZetaZero oddAnchor object.slope
    (arithmetic object.data.stat) := by
  rw [← object.full_eq]
  exact object.completion.readout expansion compact

theorem reads : Reads object.data.stat (arithmetic object.data.stat) := by
  intro j
  refine ⟨fun N => ∑' i, object.completion.onAxis (oddTest j N) i, compact j, ?_⟩
  rw [object.completion.arithmetic_eq expansion compact j]
  exact object.completion.test_limit expansion j

/-- A statistic known to recover the full response cannot be substituted
for the critical statistic without settling the line criterion. -/
theorem match_full_iff {P : ℕ → TestFunction → ℝ} (hp : Reads P object.slope) :
    OrderedMatch P object.data.stat ↔ RiemannHypothesis := by
  rw [orderedMatch_iff reads]
  constructor
  · intro hm
    have he := hp.eq.symm.trans hm.eq
    have hline : ∀ s, IsMathlibNontrivialZetaZero s → s.re = (1:ℝ)/2 := by
      apply readout.iff_sparse.mpr
      refine (Eventually.of_forall ?_).frequently
      intro j
      rw [congrFun he j, sub_self, mul_zero]
      exact zero_le_one
    exact fun s hz ht h1 => hline s ⟨hz, ht, h1⟩
  · intro hrh
    have he : object.slope = arithmetic object.data.stat := by
      funext j
      have hz : axisKernel (oddAnchor j) =ᵐ[readout.divisor] (fun _ => 0) := by
        filter_upwards [readout.support] with p h
        obtain ⟨s, hs, hps⟩ := h
        simp [axisKernel, hps, hrh s hs.1 hs.2.1 hs.2.2]
      apply sub_eq_zero.mp
      rw [readout.gap, integral_congr_ae hz, integral_zero]
    rw [← he]
    exact hp

end Xi

#print axioms Xi.coeff_power
#print axioms Xi.object
#print axioms Xi.compact
#print axioms Xi.growth
#print axioms Xi.expansion
#print axioms Xi.readout
#print axioms Xi.reads
#print axioms Xi.match_full_iff

end Secondgen.Admission.OddURH.GrandReadout

end
