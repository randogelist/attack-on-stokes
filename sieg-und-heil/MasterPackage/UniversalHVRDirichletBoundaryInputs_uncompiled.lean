import MasterPackage.UniversalHVRGaussianWindow_uncompiled
import LanglandsAssembly.AHVRPNTFixedTailPrincipalCellIdentity
import LanglandsAssembly.AHVRPNTFixedTailBoundaryL1
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
noncomputable section

open Filter Set MeasureTheory
open scoped BigOperators Topology

namespace MasterPackage.UniversalHVRDirichletBoundaryInputs

open LanglandsAssembly
open LanglandsAssembly.AHVRPNTSharpCutoff
open LanglandsAssembly.AHVRPNTFixedTailPrincipalCellIdentity
open MasterPackage.UniversalAHVRPNTAbelBoundary
open MasterPackage.UniversalHVRArithmeticExponent
open MasterPackage.UniversalHVRRealBoundaryLift
open MasterPackage.UniversalHVRGaussianWindow

/-!
# Literal arithmetic inputs for the Gaussian boundary lift

This source-only candidate discharges the elementary polynomial mass
bound and the principal sum-integral discrepancy. It consumes sharp
reconstruction only as an explicit characterwise hypothesis. The final
Euler normalization of the actual completed functions remains separate.

The principal coefficient is Lambda(n)-1. Its discrete subtraction
differs from the integral subtraction on a compact height interval by
a bounded quadrature error, not by an additional arithmetic hypothesis.
-/

def correctedCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  twistCoeff χ n - (if q = 1 then 1 else 0)

theorem dirichlet_value_norm_le_one
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (a : ZMod q) :
    ‖χ a‖ ≤ 1 := by
  classical
  by_cases hu : IsUnit a
  · haveI : NeZero (Fintype.card (ZMod q)ˣ) :=
      ⟨(Fintype.card_pos : 0 < Fintype.card (ZMod q)ˣ).ne'⟩
    have hh := Complex.norm_eq_one_of_mem_rootsOfUnity
      (MulChar.apply_mem_rootsOfUnity (χ := χ) hu.unit)
    have he : ‖χ a‖ = 1 := by
      simpa only [MulChar.coe_equivToUnitHom, IsUnit.unit_spec] using hh
    exact he.le
  · rw [MulChar.map_nonunit χ hu, norm_zero]
    norm_num

theorem correctedCoeff_norm_le_nat
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (n : ℕ) (hn : 2 ≤ n) :
    ‖correctedCoeff χ n‖ ≤ (n : ℝ) := by
  have hc := dirichlet_value_norm_le_one q χ (n : ZMod q)
  have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n :=
    ArithmeticFunction.vonMangoldt_nonneg
  have htw : ‖twistCoeff χ n‖ ≤ Real.log (n : ℝ) := by
    unfold twistCoeff
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΛ]
    calc
      _ ≤ 1 * ArithmeticFunction.vonMangoldt n :=
        mul_le_mul_of_nonneg_right hc hΛ
      _ ≤ _ := by simpa only [one_mul] using
        (ArithmeticFunction.vonMangoldt_le_log (n := n))
  have hδ : ‖(if q = 1 then (1 : ℂ) else 0)‖ ≤ 1 := by
    split_ifs <;> simp
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  calc
    ‖correctedCoeff χ n‖ ≤
        ‖twistCoeff χ n‖ + ‖(if q = 1 then (1 : ℂ) else 0)‖ :=
      norm_sub_le _ _
    _ ≤ Real.log (n : ℝ) + 1 := add_le_add htw hδ
    _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos hn0]

/-- Every arithmetic coefficient bounded by n has a uniform polynomial
frequency-mass bound, with exponent 2 and constant 1. -/
theorem POLYNOMIAL_FREQUENCY_MASS_OF_LINEAR_COEFF
    (c : ℕ → ℂ) (hc : ∀ n : ℕ, 2 ≤ n → ‖c n‖ ≤ (n : ℝ)) :
    PolynomialFrequencyMass (boundaryAmplitude c) boundaryFrequency := by
  classical
  have hamp (j : ℕ) : ‖boundaryAmplitude c j‖ ≤ ((j + 2 : ℕ) : ℝ) := by
    have hj0 : 0 < ((j + 2 : ℕ) : ℝ) := by positivity
    have hj1 : 1 ≤ ((j + 2 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ j + 2 by omega)
    have hkernel : ‖dirichletKernel j (criticalPoint 0)‖ ≤ 1 := by
      rw [dirichletKernel_eq_cpow, ← Complex.ofReal_natCast,
        norm_cpow_neg_criticalPoint _ _ hj0]
      exact Real.rpow_le_one_of_one_le_of_nonpos hj1 (by norm_num)
    unfold boundaryAmplitude
    rw [norm_mul]
    calc
      _ ≤ ‖c (j + 2)‖ * 1 := mul_le_mul_of_nonneg_left hkernel (norm_nonneg _)
      _ ≤ _ := by simpa only [mul_one] using hc (j + 2) (by omega)
  refine ⟨2, 1, by norm_num, by norm_num, ?_⟩
  intro m u hu
  let X := Real.exp u
  let N := Nat.floor X
  let S := (Finset.range m).filter (fun j => boundaryFrequency j ≤ u)
  have hX : 0 < X := Real.exp_pos _
  have hindex : ∀ j ∈ S, ((j + 2 : ℕ) : ℝ) ≤ X := by
    intro j hj
    have hlog := (Finset.mem_filter.mp hj).2
    unfold boundaryFrequency at hlog
    exact (Real.log_le_iff_le_exp (by positivity)).mp hlog
  have hsub : S ⊆ Finset.range N := by
    intro j hj
    have hn : j + 2 ≤ N := Nat.le_floor (hindex j hj)
    exact Finset.mem_range.mpr (by omega)
  have hcard : (S.card : ℝ) ≤ X :=
    (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (by simpa only [Finset.card_range, N] using Nat.floor_le hX.le)
  have hsum : lowMass (boundaryAmplitude c) boundaryFrequency m u =
      ∑ j ∈ S, ‖boundaryAmplitude c j‖ := by
    unfold lowMass S
    rw [Finset.sum_filter]
  rw [hsum]
  calc
    _ ≤ ∑ _j ∈ S, X :=
      Finset.sum_le_sum (fun j hj => (hamp j).trans (hindex j hj))
    _ = (S.card : ℝ) * X := by simp [nsmul_eq_mul]
    _ ≤ X * X := mul_le_mul_of_nonneg_right hcard hX.le
    _ = 1 * Real.exp (2 * u) := by
      dsimp [X]
      rw [show 2 * u = u + u by ring, Real.exp_add, one_mul]

theorem DIRICHLET_CORRECTED_POLYNOMIAL_MASS
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    PolynomialFrequencyMass (boundaryAmplitude (correctedCoeff χ))
      boundaryFrequency :=
  POLYNOMIAL_FREQUENCY_MASS_OF_LINEAR_COEFF _ (correctedCoeff_norm_le_nat q χ)

def criticalWeight (t x : ℝ) : ℂ := (x : ℂ) ^ (-(criticalPoint t))

theorem criticalPoint_ne_zero (t : ℝ) : criticalPoint t ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  norm_num [criticalPoint, Complex.add_re, Complex.mul_re] at h'

theorem criticalPoint_norm_le (t : ℝ) : ‖criticalPoint t‖ ≤ 1 / 2 + |t| := by
  unfold criticalPoint
  calc
    _ ≤ ‖((1 / 2 : ℝ) : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = _ := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]

def criticalDerivative (t x : ℝ) : ℂ :=
  -(criticalPoint t) * (x : ℂ) ^ (-(criticalPoint t) - 1)

theorem criticalWeight_hasDerivAt (t x : ℝ) (hx : 0 < x) :
    HasDerivAt (criticalWeight t) (criticalDerivative t x) x :=
  Complex.hasDerivAt_ofReal_cpow_const hx.ne'
    (neg_ne_zero.mpr (criticalPoint_ne_zero t))

theorem criticalDerivative_norm (t x : ℝ) (hx : 0 < x) :
    ‖criticalDerivative t x‖ =
      ‖criticalPoint t‖ * x ^ (-(3 / 2 : ℝ)) := by
  unfold criticalDerivative
  rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  have he : (-(criticalPoint t) - 1).re = -(3 / 2 : ℝ) := by
    norm_num [criticalPoint, Complex.sub_re, Complex.neg_re, Complex.add_re,
      Complex.mul_re] <;> ring
  rw [he]

/-- A unit-cell quadrature discrepancy, with the right endpoint sample. -/
def cellDiscrepancy (t : ℝ) (n : ℕ) : ℂ :=
  criticalWeight t ((n + 1 : ℕ) : ℝ) -
    ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), criticalWeight t x

theorem CRITICAL_CELL_DISCREPANCY_BOUND (t : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ‖cellDiscrepancy t n‖ ≤
      ‖criticalPoint t‖ * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  let a : ℝ := n
  let b : ℝ := ((n + 1 : ℕ) : ℝ)
  let C := ‖criticalPoint t‖ * a ^ (-(3 / 2 : ℝ))
  have ha : 0 < a := by dsimp [a]; exact_mod_cast (show 0 < n by omega)
  have hab : a ≤ b := by dsimp [a,b]; push_cast; linarith
  have hlen : b - a = 1 := by dsimp [a,b]; push_cast; ring
  have hC : 0 ≤ C := mul_nonneg (norm_nonneg _) (Real.rpow_nonneg ha.le _)
  have hder : ∀ x ∈ Icc a b, ‖criticalDerivative t x‖ ≤ C := by
    intro x hx
    rw [criticalDerivative_norm t x (ha.trans_le hx.1)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ha hx.1 (by norm_num)) (norm_nonneg _)
  have hpoint : ∀ x ∈ Icc a b, ‖criticalWeight t b - criticalWeight t x‖ ≤ C := by
    intro x hx
    have hh := norm_image_sub_le_of_norm_deriv_le_segment'
      (a := x) (b := b) (f := criticalWeight t) (f' := criticalDerivative t)
      (C := C)
      (fun y hy => (criticalWeight_hasDerivAt t y
        (ha.trans_le (hx.1.trans hy.1))).hasDerivWithinAt)
      (fun y hy => hder y ⟨hx.1.trans hy.1, hy.2.le⟩)
      b ⟨hx.2, le_rfl⟩
    exact hh.trans (by
      calc
        C * (b - x) ≤ C * 1 := mul_le_mul_of_nonneg_left
          (by linarith [hx.1]) hC
        _ = C := mul_one _)
  have hfi : IntervalIntegrable (criticalWeight t) volume a b :=
    cellPower_intervalIntegrable n hn (criticalPoint t)
  have heq : cellDiscrepancy t n =
      ∫ x in a..b, criticalWeight t b - criticalWeight t x := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hfi,
      intervalIntegral.integral_const, hlen, one_smul]
    rfl
  rw [heq]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (C := C)
    (f := fun x => criticalWeight t b - criticalWeight t x) (by
      intro x hx
      rw [uIoc_of_le hab] at hx
      exact hpoint x ⟨hx.1.le, hx.2⟩)
  simpa only [hlen, abs_one, mul_one, C, a] using hh

def principalDiscrepancy (m : ℕ) (t : ℝ) : ℂ :=
  (∑ j ∈ Finset.range m, criticalWeight t ((j + 2 : ℕ) : ℝ)) -
    ∫ x in (1 : ℝ)..((m + 1 : ℕ) : ℝ), criticalWeight t x

theorem principalDiscrepancy_eq_sum (m : ℕ) (t : ℝ) :
    principalDiscrepancy m t =
      ∑ j ∈ Finset.range m, cellDiscrepancy t (j + 1) := by
  induction m with
  | zero => simp [principalDiscrepancy]
  | succ m ih =>
      have hfi : IntervalIntegrable (criticalWeight t) volume 1
          ((m + 1 : ℕ) : ℝ) := by
        unfold criticalWeight
        apply intervalIntegral.intervalIntegrable_cpow
        right
        rw [uIcc_of_le (by exact_mod_cast (show 1 ≤ m + 1 by omega))]
        simp
      have hcell := cellPower_intervalIntegrable (m + 1) (by omega)
        (criticalPoint t)
      have hadd := intervalIntegral.integral_add_adjacent_intervals hfi hcell
      have he : principalDiscrepancy (m + 1) t =
          principalDiscrepancy m t + cellDiscrepancy t (m + 1) := by
        unfold principalDiscrepancy cellDiscrepancy
        rw [Finset.sum_range_succ, ← hadd]
        ring
      rw [he, ih, Finset.sum_range_succ]

def quadratureMass : ℝ :=
  ∑' j : ℕ, (((j + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))

theorem quadratureMass_nonneg : 0 ≤ quadratureMass :=
  tsum_nonneg (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem PRINCIPAL_DISCREPANCY_UNIFORM
    (m : ℕ) (t : ℝ) :
    ‖principalDiscrepancy m t‖ ≤ (1 / 2 + |t|) * quadratureMass := by
  have hs : Summable (fun j : ℕ => (((j + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))) :=
    (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.mpr (by norm_num))
  rw [principalDiscrepancy_eq_sum]
  calc
    _ ≤ ∑ j ∈ Finset.range m, ‖cellDiscrepancy t (j + 1)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range m, ‖criticalPoint t‖ *
        (((j + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
      Finset.sum_le_sum (fun j _ => CRITICAL_CELL_DISCREPANCY_BOUND t (j + 1) (by omega))
    _ = ‖criticalPoint t‖ * ∑ j ∈ Finset.range m,
        (((j + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by rw [Finset.mul_sum]
    _ ≤ ‖criticalPoint t‖ * quadratureMass :=
      mul_le_mul_of_nonneg_left (hs.sum_le_tsum (Finset.range m)
        (fun j _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)) (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (criticalPoint_norm_le t) quadratureMass_nonneg

theorem rawPrefix_eq_primeSum
    (q : ℕ) (χ : DirichletCharacter ℂ q) (m : ℕ) (t : ℝ) :
    boundaryPrefix (twistCoeff χ) m t = primeSum χ (m + 1) (criticalPoint t) := by
  unfold boundaryPrefix dirichletPrefix primeSum
  rw [show m + 1 + 1 = 2 + m by omega, Finset.sum_range_add]
  have hsmall : (∑ j ∈ Finset.range 2,
      LSeries.term (twistCoeff χ) (criticalPoint t) j) = 0 := by
    norm_num [Finset.sum_range_succ, LSeries.term_zero, LSeries.term_of_ne_zero,
      twistCoeff]
  rw [hsmall, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  rw [dirichletKernel_eq_cpow, LSeries.term_of_ne_zero (show 2 + j ≠ 0 by omega),
    Complex.cpow_neg, div_eq_mul_inv, Nat.add_comm 2 j]

theorem kernel_eq_criticalWeight (j : ℕ) (t : ℝ) :
    dirichletKernel j (criticalPoint t) = criticalWeight t ((j + 2 : ℕ) : ℝ) := by
  rw [dirichletKernel_eq_cpow]
  simp only [criticalWeight, Complex.ofReal_natCast]

/-- Exact cutoff conversion with a single bounded principal error. -/
theorem CORRECTED_PREFIX_READOUT
    (q : ℕ) (χ : DirichletCharacter ℂ q) (m : ℕ) (t : ℝ) :
    boundaryPrefix (correctedCoeff χ) m t =
      correctedPrimeSum χ (m + 1) (criticalPoint t) -
        (if q = 1 then principalDiscrepancy m t else 0) := by
  have hsplit : boundaryPrefix (correctedCoeff χ) m t =
      boundaryPrefix (twistCoeff χ) m t -
        (if q = 1 then
          ∑ j ∈ Finset.range m, criticalWeight t ((j + 2 : ℕ) : ℝ)
         else 0) := by
    unfold boundaryPrefix dirichletPrefix correctedCoeff
    by_cases hq : q = 1
    · simp only [if_pos hq, sub_mul, one_mul, Finset.sum_sub_distrib,
        kernel_eq_criticalWeight]
    · simp [hq]
  rw [hsplit, rawPrefix_eq_primeSum]
  unfold correctedPrimeSum principalDiscrepancy
  by_cases hq : q = 1
  · simp only [if_pos hq, criticalWeight]
    ring
  · simp [hq]

theorem CORRECTED_PREFIX_LOCAL_L1_READOUT
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∀ T : ℝ, 0 < T → ∃ E : ℝ, 0 ≤ E ∧
      ∀ m : ℕ, localL1 (fun t => (boundaryPrefix (correctedCoeff χ) m t).re) T ≤
        localL1 (boundarySum χ (m + 1)) T + E := by
  intro T hT
  let K := (1 / 2 + T) * quadratureMass
  have hK : 0 ≤ K := mul_nonneg (by linarith) quadratureMass_nonneg
  refine ⟨(2 * T) * K, by positivity, ?_⟩
  intro m
  have hp (t : ℝ) (ht : t ∈ Icc (-T) T) :
      |(boundaryPrefix (correctedCoeff χ) m t).re| ≤
        |boundarySum χ (m + 1) t| + K := by
    rw [CORRECTED_PREFIX_READOUT, Complex.sub_re]
    change |boundarySum χ (m + 1) t -
      (if q = 1 then principalDiscrepancy m t else 0).re| ≤ _
    have hTt : |t| ≤ T := abs_le.mpr ht
    have he : |(if q = 1 then principalDiscrepancy m t else 0).re| ≤ K := by
      by_cases hq : q = 1
      · rw [if_pos hq]
        exact (Complex.abs_re_le_norm _).trans
          ((PRINCIPAL_DISCREPANCY_UNIFORM m t).trans
            (mul_le_mul_of_nonneg_right (by linarith) quadratureMass_nonneg))
      · simp only [if_neg hq, Complex.zero_re, abs_zero]
        exact hK
    have htriangle : |boundarySum χ (m + 1) t -
        (if q = 1 then principalDiscrepancy m t else 0).re| ≤
        |boundarySum χ (m + 1) t| +
          |(if q = 1 then principalDiscrepancy m t else 0).re| := by
      simpa only [Real.norm_eq_abs] using
        (norm_sub_le (boundarySum χ (m + 1) t)
          ((if q = 1 then principalDiscrepancy m t else 0).re))
    exact htriangle.trans (add_le_add_left he _)
  have hcont : Continuous (fun t => (boundaryPrefix (correctedCoeff χ) m t).re) := by
    simp_rw [← BOUNDARY_SIGNAL_EQ]
    exact Complex.continuous_re.comp (signal_continuous _ _ _)
  have hbc : Continuous (boundarySum χ (m + 1)) :=
    AHVRPNTFixedTailBoundaryL1.BOUNDARY_SUM_CONTINUOUS χ (m + 1) (by omega)
  have hbi : IntegrableOn (fun t => |boundarySum χ (m + 1) t|)
      (Icc (-T) T) := hbc.abs.integrableOn_Icc
  have hki : IntegrableOn (fun _ : ℝ => K) (Icc (-T) T) := integrableOn_const
  unfold localL1
  calc
    _ ≤ ∫ t in Icc (-T) T, |boundarySum χ (m + 1) t| + K :=
      setIntegral_mono_on hcont.abs.integrableOn_Icc (hbi.add hki)
        measurableSet_Icc hp
    _ = _ := by
      rw [integral_add hbi hki, setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le (by linarith : -T ≤ T)]
      ring

/-- Only literal sharp reconstruction remains in the characterwise
arithmetic cancellation statement. All Gaussian and mass/readout
providers are theorem candidates, not additional arguments. -/
theorem AHVRPNT_TO_CORRECTED_UNTWISTED_SUBPOLYNOMIAL
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hprim : χ.IsPrimitive) (hSharp : SharpReconstruction χ) :
    ∀ ε : ℝ, 0 < ε → UntwistedPowerEnvelope (correctedCoeff χ) ε :=
  UNTWISTED_SUBPOLYNOMIAL_OF_REAL_BOUNDARY (correctedCoeff χ)
    (DIRICHLET_CORRECTED_POLYNOMIAL_MASS q χ)
    (AHVRPNT_TO_REAL_BOUNDARY_PACKET_OF_BOUNDED_READOUT q χ hprim hSharp
      (correctedCoeff χ) (CORRECTED_PREFIX_LOCAL_L1_READOUT q χ))
    GAUSSIAN_WINDOW_SUPPLY_NATIVE

/-- The actual completed-function Euler identity and analytic pole
correction are the remaining readouts. For the principal datum the
correction contains 1/(s-1) - (zeta(s)-1), with its removable value at 1.
No universal family transfer is inferred from this characterwise result. -/
theorem ZERO_EXCLUSION_OF_AHVRPNT_CORRECTED_EULER
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hprim : χ.IsPrimitive) (hSharp : SharpReconstruction χ)
    (F correction : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hanchor : ∀ b : ℝ, 0 ≤ b → F (2 + (b : ℂ)) ≠ 0)
    (hcorr : AnalyticOnNhd ℂ correction rightDomain)
    (heuler : ∀ s : ℂ, 1 < s.re →
      Tendsto (fun m => (correction s - dirichletPrefix (correctedCoeff χ) m s) *
        F s) atTop (𝓝 (deriv F s))) :
    ∀ z : ℂ, (1 / 2 : ℝ) < z.re → F z ≠ 0 := by
  intro z hz
  let ε : ℝ := (z.re - 1 / 2) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  exact ZERO_EXCLUSION_OF_UNTWISTED_EXPONENT F correction hF hanchor hcorr
    (correctedCoeff χ) ε hε.le
    (AHVRPNT_TO_CORRECTED_UNTWISTED_SUBPOLYNOMIAL q χ hprim hSharp ε hε)
    heuler z (by dsimp [ε]; linarith)

end MasterPackage.UniversalHVRDirichletBoundaryInputs

#print axioms MasterPackage.UniversalHVRDirichletBoundaryInputs.DIRICHLET_CORRECTED_POLYNOMIAL_MASS
#print axioms MasterPackage.UniversalHVRDirichletBoundaryInputs.CRITICAL_CELL_DISCREPANCY_BOUND
#print axioms MasterPackage.UniversalHVRDirichletBoundaryInputs.CORRECTED_PREFIX_LOCAL_L1_READOUT
#print axioms MasterPackage.UniversalHVRDirichletBoundaryInputs.AHVRPNT_TO_CORRECTED_UNTWISTED_SUBPOLYNOMIAL
#print axioms MasterPackage.UniversalHVRDirichletBoundaryInputs.ZERO_EXCLUSION_OF_AHVRPNT_CORRECTED_EULER
