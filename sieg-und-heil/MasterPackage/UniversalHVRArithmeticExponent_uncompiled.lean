import MasterPackage.UniversalAHVRPNTAbelBoundary_uncompiled
import MasterPackage.UniversalHVREulerSeedRadius_uncompiled
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option autoImplicit false
noncomputable section

open Filter Set Metric
open scoped BigOperators Topology

namespace MasterPackage.UniversalHVRArithmeticExponent

open LanglandsAssembly
open LanglandsAssembly.AHVRPNTSharpCutoff
open LanglandsAssembly.GrandRHTaylorObstruction
open LanglandsAssembly.GrandRHArithmeticSkeleton
open LanglandsAssembly.AHVRPNTFixedTailPolynomialBanachAbel
open MasterPackage.UniversalAHVRPNTAbelBoundary
open MasterPackage.UniversalHVRExactRadius
open MasterPackage.UniversalHVREulerSeedRadius

/-!
One-height arithmetic cancellation, complex Abel phase transport, and
quantitative HVR radius propagation. Source-only candidate.

The corrected coefficients and analytic correction must have the literal
Euler readout. In particular, a principal pole must be subtracted in
a compatible way. The power bound is not asserted for arbitrary L-data.
-/

def phase (t : ℝ) (j : ℕ) : ℂ :=
  Complex.exp (Complex.I * ((-t * Real.log ((j + 2 : ℕ) : ℝ) : ℝ) : ℂ))

theorem phase_norm (t : ℝ) (j : ℕ) : ‖phase t j‖ = 1 := by
  unfold phase
  exact Complex.norm_exp_I_mul_ofReal _

theorem phase_step_le (t : ℝ) (j : ℕ) :
    ‖phase t (j + 1) - phase t j‖ ≤
      |t| * (Real.log (((j + 1) + 2 : ℕ) : ℝ) -
        Real.log ((j + 2 : ℕ) : ℝ)) := by
  let x : ℝ := -t * Real.log ((j + 2 : ℕ) : ℝ)
  let y : ℝ := -t * Real.log (((j + 1) + 2 : ℕ) : ℝ)
  have he : Complex.exp (Complex.I * (y : ℂ)) -
      Complex.exp (Complex.I * (x : ℂ)) =
      Complex.exp (Complex.I * (x : ℂ)) *
        (Complex.exp (Complex.I * ((y - x : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 1
    push_cast
    ring
  change ‖Complex.exp (Complex.I * (y : ℂ)) -
    Complex.exp (Complex.I * (x : ℂ))‖ ≤ _
  rw [he, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  have hl : Real.log ((j + 2 : ℕ) : ℝ) ≤
      Real.log (((j + 1) + 2 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (show j + 2 ≤ j + 1 + 2 by omega))
  calc
    _ ≤ ‖y - x‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = _ := by
      rw [Real.norm_eq_abs]
      have hxy : y - x = -t * (Real.log (((j + 1) + 2 : ℕ) : ℝ) -
        Real.log ((j + 2 : ℕ) : ℝ)) := by dsimp [x,y]; ring
      rw [hxy, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr hl)]

theorem phase_total_variation_le (t : ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range (m - 1), ‖phase t (j + 1) - phase t j‖) ≤
      |t| * Real.log ((m + 2 : ℕ) : ℝ) := by
  let L : ℕ → ℝ := fun j => Real.log ((j + 2 : ℕ) : ℝ)
  have htel : (∑ j ∈ Finset.range (m - 1), (L (j + 1) - L j)) =
      L (m - 1) - L 0 := Finset.sum_range_sub L (m - 1)
  have hl : L (m - 1) ≤ L m := by
    dsimp [L]
    exact Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.add_le_add_right (Nat.sub_le m 1) 2)
  have hL0 : 0 ≤ L 0 := Real.log_nonneg (by dsimp [L]; norm_num)
  calc
    _ ≤ ∑ j ∈ Finset.range (m - 1), |t| * (L (j + 1) - L j) :=
      Finset.sum_le_sum (fun j _ => phase_step_le t j)
    _ = |t| * (L (m - 1) - L 0) := by rw [← Finset.mul_sum, htel]
    _ ≤ |t| * L m :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
    _ = _ := rfl

theorem boundary_kernel_phase (j : ℕ) (t : ℝ) :
    dirichletKernel j (criticalPoint t) =
      phase t j * dirichletKernel j (criticalPoint 0) := by
  unfold dirichletKernel phase
  rw [← Complex.exp_add]
  congr 1
  unfold criticalPoint
  push_cast
  ring

/-- Finite Abel bound with complex phases, requiring only one real-axis
prefix envelope. All height dependence is explicit. -/
theorem BOUNDARY_PHASE_ABEL_BOUND
    (c : ℕ → ℂ) (m : ℕ) (t B : ℝ) (hB : 0 ≤ B)
    (hprefix : ∀ j ≤ m, ‖boundaryPrefix c j 0‖ ≤ B) :
    ‖boundaryPrefix c m t‖ ≤
      B * (1 + |t| * Real.log ((m + 2 : ℕ) : ℝ)) := by
  let g : ℕ → ℂ := fun j => c (j + 2) * dirichletKernel j (criticalPoint 0)
  have hsum : boundaryPrefix c m t =
      ∑ j ∈ Finset.range m, phase t j • g j := by
    unfold boundaryPrefix dirichletPrefix
    apply Finset.sum_congr rfl
    intro j _
    rw [boundary_kernel_phase, smul_eq_mul]
    dsimp [g]
    ring
  have hp (j : ℕ) : (∑ i ∈ Finset.range j, g i) = boundaryPrefix c j 0 := rfl
  rw [hsum, Finset.sum_range_by_parts]
  simp_rw [hp]
  have hlast : ‖phase t (m - 1) • boundaryPrefix c m 0‖ ≤ B := by
    rw [norm_smul, phase_norm, one_mul]
    exact hprefix m le_rfl
  have htail :
      ‖∑ j ∈ Finset.range (m - 1),
          (phase t (j + 1) - phase t j) • boundaryPrefix c (j + 1) 0‖ ≤
      B * (|t| * Real.log ((m + 2 : ℕ) : ℝ)) := by
    calc
      _ ≤ ∑ j ∈ Finset.range (m - 1),
          ‖(phase t (j + 1) - phase t j) • boundaryPrefix c (j + 1) 0‖ :=
        norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (m - 1), B * ‖phase t (j + 1) - phase t j‖ := by
        apply Finset.sum_le_sum
        intro j hj
        have hle : j + 1 ≤ m := by
          have := Finset.mem_range.mp hj
          omega
        rw [norm_smul, mul_comm B]
        exact mul_le_mul_of_nonneg_left (hprefix (j + 1) hle) (norm_nonneg _)
      _ = B * ∑ j ∈ Finset.range (m - 1),
          ‖phase t (j + 1) - phase t j‖ := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (phase_total_variation_le t m) hB
  exact (norm_sub_le _ _).trans (by
    calc
      _ ≤ B + B * (|t| * Real.log ((m + 2 : ℕ) : ℝ)) := add_le_add hlast htail
      _ = _ := by ring)

def UntwistedPowerEnvelope (c : ℕ → ℂ) (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
    ‖boundaryPrefix c m 0‖ ≤ C * ((m + 2 : ℕ) : ℝ) ^ a

theorem TWISTED_BOUND_OF_UNTWISTED_POWER
    (c : ℕ → ℂ) (a C : ℝ) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (h : ∀ m : ℕ, ‖boundaryPrefix c m 0‖ ≤ C * ((m + 2 : ℕ) : ℝ) ^ a)
    (m : ℕ) (t : ℝ) :
    ‖boundaryPrefix c m t‖ ≤ C * ((m + 2 : ℕ) : ℝ) ^ a *
      (1 + |t| * Real.log ((m + 2 : ℕ) : ℝ)) := by
  apply BOUNDARY_PHASE_ABEL_BOUND c m t _ (by positivity)
  intro j hj
  exact (h j).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_right hj 2) ha) hC)

/-- A bounded zero-height prefix gives the existing all-height
subpolynomial condition. The logarithm is absorbed into any power. -/
theorem BOUNDARY_SUBPOLYNOMIAL_OF_UNTWISTED_BOUNDED
    (c : ℕ → ℂ) (h : UntwistedPowerEnvelope c 0) :
    BoundarySubpolynomial c := by
  obtain ⟨C, hC, hc⟩ := h
  intro T a hT ha
  refine ⟨C * (1 + T / a), by positivity, ?_⟩
  intro m t ht
  let x : ℝ := ((m + 2 : ℕ) : ℝ)
  have hx : 0 < x := by dsimp [x]; positivity
  have hx1 : 1 ≤ x := by dsimp [x]; positivity
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hxpow : 1 ≤ x ^ a := Real.one_le_rpow hx1 ha.le
  have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx a)
  rw [Real.log_rpow hx] at hl
  have hlogpow : Real.log x ≤ x ^ a / a := by
    apply (le_div_iff₀ ha).2
    nlinarith only [hl]
  have hb : ∀ j : ℕ, ‖boundaryPrefix c j 0‖ ≤ C := by
    intro j
    simpa only [Real.rpow_zero, mul_one] using hc j
  have hs := BOUNDARY_PHASE_ABEL_BOUND c m t C hC (fun j _ => hb j)
  change ‖boundaryPrefix c m t‖ ≤ C * (1 + T / a) * x ^ a
  calc
    _ ≤ C * (1 + |t| * Real.log x) := hs
    _ ≤ C * (1 + T * (x ^ a / a)) := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact add_le_add_left ((mul_le_mul_of_nonneg_right ht hlog).trans
        (mul_le_mul_of_nonneg_left hlogpow hT.le)) _
    _ ≤ C * (x ^ a + T * (x ^ a / a)) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hxpow _) hC
    _ = _ := by ring

/-- Translate the abscissa by changing the literal coefficient weight. -/
def shiftCoeff (c : ℕ → ℂ) (b : ℝ) (n : ℕ) : ℂ :=
  c n * Complex.exp ((Real.log (n : ℝ) : ℂ) * (-(b : ℂ)))

theorem dirichletPrefix_shift (c : ℕ → ℂ) (b : ℝ) (m : ℕ) (s : ℂ) :
    dirichletPrefix (shiftCoeff c b) m s =
      dirichletPrefix c m (s + (b : ℂ)) := by
  unfold dirichletPrefix
  apply Finset.sum_congr rfl
  intro j _
  unfold shiftCoeff dirichletKernel
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- The already registered polynomial Abel estimate bounds the shifted
zero-height prefix whenever the shift exceeds the original exponent. -/
theorem SHIFTED_UNTWISTED_BOUNDED
    (c : ℕ → ℂ) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b)
    (h : UntwistedPowerEnvelope c a) :
    UntwistedPowerEnvelope (shiftCoeff c b) 0 := by
  obtain ⟨C, hC, hc⟩ := h
  let s := criticalPoint 0 + (b : ℂ)
  have hre : s.re - 1 / 2 = b := by
    simp [s, criticalPoint, Complex.add_re] <;> ring
  have him : s.im = 0 := by simp [s, criticalPoint, Complex.add_im]
  have hba : a < s.re - 1 / 2 := by rw [hre]; exact hab
  have hbound : ∀ j : ℕ, ‖boundaryPrefix c j s.im‖ ≤
      C * ((j + 2 : ℕ) : ℝ) ^ a := by
    intro j
    rw [him]
    exact hc j
  let K := C * polynomialAbelCoefficient a b * Real.rpow 2 (a - b)
  have hK : 0 ≤ K := mul_nonneg
    (mul_nonneg hC (polynomialAbelCoefficient_nonneg a b ha (ha.trans_lt hab) hab))
    (Real.rpow_nonneg (by norm_num) _)
  refine ⟨K, hK, ?_⟩
  intro m
  have ht := DIRICHLET_PREFIX_TAIL_OF_BOUNDARY_ENVELOPE
    c C a hC ha 0 m s hba hbound
  rw [hre] at ht
  have hz : dirichletPrefix c 0 s = 0 := by simp [dirichletPrefix]
  simp only [zero_add, hz, sub_zero, Nat.cast_ofNat] at ht
  unfold boundaryPrefix
  rw [dirichletPrefix_shift]
  simpa only [s, K, Real.rpow_zero, mul_one] using ht

/-- Single-height power cancellation yields a holomorphic logarithmic
derivative on the shifted half-plane. A strict shift is sufficient;
no boundary convergence at the limiting exponent is assumed. -/
theorem ZERO_EXCLUSION_OF_UNTWISTED_EXPONENT
    (F correction : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hanchor : ∀ b : ℝ, 0 ≤ b → F (2 + (b : ℂ)) ≠ 0)
    (hcorr : AnalyticOnNhd ℂ correction rightDomain)
    (c : ℕ → ℂ) (a : ℝ) (ha : 0 ≤ a)
    (hbound : UntwistedPowerEnvelope c a)
    (heuler : ∀ s : ℂ, 1 < s.re →
      Tendsto (fun m => (correction s - dirichletPrefix c m s) * F s)
        atTop (𝓝 (deriv F s))) :
    ∀ z : ℂ, 1 / 2 + a < z.re → F z ≠ 0 := by
  intro z hz
  let b : ℝ := (a + (z.re - 1 / 2)) / 2
  have hab : a < b := by dsimp [b]; linarith
  have hb : 0 ≤ b := ha.trans hab.le
  have hshift := BOUNDARY_SUBPOLYNOMIAL_OF_UNTWISTED_BOUNDED
    (shiftCoeff c b) (SHIFTED_UNTWISTED_BOUNDED c a b ha hab hbound)
  obtain ⟨G, hG, hlim⟩ :=
    DIRICHLET_ANALYTIC_LIMIT_OF_BOUNDARY (shiftCoeff c b) hshift
  let Fb : ℂ → ℂ := fun s => F (s + (b : ℂ))
  let J : ℂ → ℂ := fun s => correction (s + (b : ℂ)) - G s
  have hFb : Differentiable ℂ Fb :=
    hF.comp (differentiable_id.add_const _)
  have hJ : AnalyticOnNhd ℂ J rightDomain := by
    intro s hs
    have hs' : s + (b : ℂ) ∈ rightDomain := by
      change (1 / 2 : ℝ) < s.re at hs
      change (1 / 2 : ℝ) < (s + (b : ℂ)).re
      simp only [Complex.add_re, Complex.ofReal_re]
      linarith
    exact ((hcorr _ hs').comp (analyticAt_id.add analyticAt_const)).sub (hG s hs)
  have hderiv (s : ℂ) : deriv Fb s = deriv F (s + (b : ℂ)) := by
    simpa only [Fb, mul_one] using
      ((hF (s + (b : ℂ))).hasDerivAt.comp s
        ((hasDerivAt_id s).add_const (b : ℂ))).deriv
  have hseed : ∀ s : ℂ, 1 < s.re → J s * Fb s = deriv Fb s := by
    intro s hs
    have hsD : s ∈ rightDomain := by
      change (1 / 2 : ℝ) < s.re
      linarith
    have hs' : 1 < (s + (b : ℂ)).re := by
      simp only [Complex.add_re, Complex.ofReal_re]
      linarith
    have hh := heuler (s + (b : ℂ)) hs'
    have hL : Tendsto (fun m => (correction (s + (b : ℂ)) -
        dirichletPrefix (shiftCoeff c b) m s) * F (s + (b : ℂ)))
        atTop (𝓝 (J s * Fb s)) :=
      (tendsto_const_nhds.sub (hlim.tendsto_at hsD)).mul tendsto_const_nhds
    simp_rw [dirichletPrefix_shift] at hL
    rw [hderiv]
    exact tendsto_nhds_unique hL hh
  have hfree := HARMONIC_EXTENSION_TO_ZERO_EXCLUSION Fb J hFb
    (hanchor b hb) hJ hseed
  have hright : (1 / 2 : ℝ) < (z - (b : ℂ)).re := by
    simp only [Complex.sub_re, Complex.ofReal_re]
    dsimp [b]
    linarith
  have hn := hfree (z - (b : ℂ)) hright
  simpa only [Fb, sub_add_cancel] using hn

def exponentRadius (a : ℝ) : ℝ := (5 - 2 * a) / (5 + 2 * a)

theorem exponentRadius_pos (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1 / 2) :
    0 < exponentRadius a := by
  unfold exponentRadius
  exact div_pos (by linarith) (by linarith)

theorem exponentRadius_le_one (a : ℝ) (ha : 0 ≤ a) :
    exponentRadius a ≤ 1 := by
  unfold exponentRadius
  apply (div_le_iff₀ (by linarith : 0 < 5 + 2 * a)).2
  linarith

theorem leftEdge_exponentRadius (a : ℝ) (ha : 0 ≤ a) :
    leftEdge (exponentRadius a) = 1 / 2 + a := by
  have hden : 5 + 2 * a ≠ 0 := by linarith
  have hsum : 1 + exponentRadius a = 10 / (5 + 2 * a) := by
    unfold exponentRadius
    field_simp [hden] <;> ring
  have hsumne : 1 + exponentRadius a ≠ 0 := by
    rw [hsum]
    exact div_ne_zero (by norm_num) hden
  unfold leftEdge
  apply (div_eq_iff hsumne).2
  unfold exponentRadius
  field_simp [hden] <;> ring

/-- Quantitative arithmetic-to-radius receiving theorem. All analytic
readouts are explicit and the only growth premise is at height zero. -/
theorem HVR_RADIUS_GE_ARITHMETIC_EXPONENT
    (F correction : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hanchor : ∀ b : ℝ, 0 ≤ b → F (2 + (b : ℂ)) ≠ 0)
    (hcorr : AnalyticOnNhd ℂ correction rightDomain)
    (c : ℕ → ℂ) (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1 / 2)
    (hbound : UntwistedPowerEnvelope c a)
    (heuler : ∀ s : ℂ, 1 < s.re →
      Tendsto (fun m => (correction s - dirichletPrefix c m s) * F s)
        atTop (𝓝 (deriv F s)))
    (d : ℕ → ℂ) (source : ℕ → ℕ → ℂ)
    (hmatch : ∀ k, Tendsto (fun n => source n k) atTop (𝓝 (d k)))
    (D : ℝ) (hD : 0 ≤ D)
    (htail : ∀ k, ‖logarithmicTaylor (fun w => F (primeCayley w)) k - d k‖ ≤ D) :
    exponentRadius a ≤ hvrRadius source := by
  let P : ℂ → ℂ := fun w => F (primeCayley w)
  have hP : AnalyticOnNhd ℂ P (ball 0 1) := by
    intro w hw
    have hw' : ‖w‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hw
    exact (hF.analyticAt (primeCayley w)).comp
      (AHVRPNTCayleyTaylorGrowth.primeCayley_analyticAt hw')
  have hR := exponentRadius_le_one a ha
  have hRpos := exponentRadius_pos a ha ha1
  have hfree : ∀ w ∈ ball (0 : ℂ) (exponentRadius a), P w ≠ 0 := by
    intro w hw
    have hw' : ‖w‖ < exponentRadius a := by
      simpa only [mem_ball, dist_zero_right] using hw
    have hedge := (leftEdge_strictAnti_of_nonneg ‖w‖ (exponentRadius a)
      (norm_nonneg _) hw').trans_le
      (primeCayley_re_ge_leftEdge w ‖w‖ (norm_nonneg _) (hw'.trans_le hR) le_rfl)
    rw [leftEdge_exponentRadius a ha] at hedge
    exact ZERO_EXCLUSION_OF_UNTWISTED_EXPONENT F correction hF hanchor hcorr
      c a ha hbound heuler (primeCayley w) hedge
  exact HVR_RADIUS_GE_ZERO_FREE_DISK P source d (exponentRadius a) hR hP
    (hfree 0 (mem_ball_self hRpos)) D hD htail hmatch hfree

end MasterPackage.UniversalHVRArithmeticExponent

#print axioms MasterPackage.UniversalHVRArithmeticExponent.BOUNDARY_PHASE_ABEL_BOUND
#print axioms MasterPackage.UniversalHVRArithmeticExponent.SHIFTED_UNTWISTED_BOUNDED
#print axioms MasterPackage.UniversalHVRArithmeticExponent.ZERO_EXCLUSION_OF_UNTWISTED_EXPONENT
#print axioms MasterPackage.UniversalHVRArithmeticExponent.HVR_RADIUS_GE_ARITHMETIC_EXPONENT
