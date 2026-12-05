import LanglandsAssembly.GrandRHHVRActualMomentReadout
import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Ring.InfiniteSum

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Topology BigOperators ENNReal

namespace LanglandsAssembly.GrandRHHVRSubexponentialCharts

open GrandRHArithmeticSkeleton GrandRHAxiomTransport
open GrandRHHVRGermContinuation GrandRHHVRActualMomentReadout

/-!
# Complex Bernstein row subexponential growth and analytic charts

This module weakens the intrinsic variation-one criterion. It uses no
positive measure, no reality of the normalized moments, and no new axiom.
The actual origin Taylor moments use exactly the previous module's
normalization. A binomial transform creates an analytic function on each
unit disk chart. The final analytic ODE is imposed on the pulled-back
entire completion, not on a quotient presumed nonvanishing.

Source-only candidate. The exact local binomial generating-function
readout is kept separate as an analytic proof obligation in this module.
A finite exact row transform, disk convergence, the slit coverage, and the
conditional zero-exclusion receiver are the intended native proof targets.
-/

def complexBernsteinCell (u : ℕ → ℂ) (N j : ℕ) : ℂ :=
  (Nat.choose N j : ℂ) *
    ∑ r ∈ Finset.range (N - j + 1),
      (-1 : ℂ) ^ r * (Nat.choose (N - j) r : ℂ) * u (j + r)

def complexRowVariation (u : ℕ → ℂ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1), ‖complexBernsteinCell u N j‖

def ComplexRowSubexponential (u : ℕ → ℂ) : Prop :=
  ∀ b : ℝ, 1 < b → ∃ C : ℝ, 0 ≤ C ∧
    ∀ N : ℕ, complexRowVariation u N ≤ C * b ^ N

def rowPolynomial (u : ℕ → ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (N + 1), complexBernsteinCell u N j * z ^ j

def binomialTransform (u : ℕ → ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1), (Nat.choose N n : ℂ) * (z - 1) ^ n * u n

/-- Complex version of the generic historical polynomial functional.
The construction is algebraic, not a measure representation. -/
def complexMomentFunctional (u : ℕ → ℂ) : Polynomial ℂ →ₗ[ℂ] ℂ :=
  Polynomial.lsum fun n => u n • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)

@[simp] theorem complexMomentFunctional_monomial
    (u : ℕ → ℂ) (n : ℕ) (c : ℂ) :
    complexMomentFunctional u (Polynomial.monomial n c) = c * u n := by
  change (Polynomial.monomial n c).sum (fun k a => u k * a) = c * u n
  simp [mul_comm]

theorem complexMomentFunctional_C_mul (u : ℕ → ℂ) (c : ℂ)
    (p : Polynomial ℂ) :
    complexMomentFunctional u (Polynomial.C c * p) =
      c * complexMomentFunctional u p := by
  simpa only [Polynomial.smul_eq_C_mul, smul_eq_mul] using
    (complexMomentFunctional u).map_smul c p

theorem complexBernstein_expansion (N j : ℕ) :
    bernsteinPolynomial ℂ N j =
      ∑ r ∈ Finset.range (N - j + 1),
        Polynomial.monomial (j + r)
          ((Nat.choose N j : ℂ) * (-1 : ℂ) ^ r *
            (Nat.choose (N - j) r : ℂ)) := by
  have hbin : (1 - Polynomial.X : Polynomial ℂ) ^ (N - j) =
      ∑ r ∈ Finset.range (N - j + 1),
        Polynomial.monomial r
          ((-1 : ℂ) ^ r * (Nat.choose (N - j) r : ℂ)) := by
    have hb : (1 - Polynomial.X : Polynomial ℂ) =
        Polynomial.C (-1 : ℂ) * Polynomial.X + 1 := by
      simp only [map_neg, map_one]
      ring
    rw [hb, add_pow]
    apply Finset.sum_congr rfl
    intro r hr
    simp only [one_pow, mul_one, mul_pow,
      ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_natCast]
    ring
  unfold bernsteinPolynomial
  rw [hbin, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
    map_natCast, pow_add]
  ring

theorem complexMomentFunctional_bernstein
    (u : ℕ → ℂ) (N j : ℕ) :
    complexMomentFunctional u (bernsteinPolynomial ℂ N j) =
      complexBernsteinCell u N j := by
  rw [complexBernstein_expansion]
  simp only [map_sum, complexMomentFunctional_monomial, complexBernsteinCell,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  ring

/-- Exact historical row transform: the polynomial in the row variable is
the binomial transform of the original moments. -/
theorem COMPLEX_BERNSTEIN_ROW_POLYNOMIAL
    (u : ℕ → ℂ) (N : ℕ) (z : ℂ) :
    rowPolynomial u N z = binomialTransform u N z := by
  let L := complexMomentFunctional u
  have hrow :
      (∑ j ∈ Finset.range (N + 1),
        Polynomial.C (z ^ j) * bernsteinPolynomial ℂ N j) =
        (Polynomial.C z * Polynomial.X + (1 - Polynomial.X)) ^ N := by
    rw [add_pow]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [bernsteinPolynomial, mul_pow, map_pow]
    ring
  have ha :
      (Polynomial.C z * Polynomial.X + (1 - Polynomial.X) : Polynomial ℂ) =
        Polynomial.C (z - 1) * Polynomial.X + 1 := by
    simp only [map_sub, map_one]
    ring
  calc
    rowPolynomial u N z =
        L (∑ j ∈ Finset.range (N + 1),
          Polynomial.C (z ^ j) * bernsteinPolynomial ℂ N j) := by
      unfold rowPolynomial
      dsimp [L]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [complexMomentFunctional_C_mul, complexMomentFunctional_bernstein]
      ring
    _ = L ((Polynomial.C (z - 1) * Polynomial.X + 1) ^ N) := by
      rw [hrow, ha]
    _ = binomialTransform u N z := by
      unfold binomialTransform
      dsimp [L]
      rw [add_pow, map_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hp :
          (Polynomial.C (z - 1) * Polynomial.X) ^ j *
              (1 : Polynomial ℂ) ^ (N - j) *
              (Nat.choose N j : Polynomial ℂ) =
            Polynomial.monomial j ((Nat.choose N j : ℂ) * (z - 1) ^ j) := by
        simp only [one_pow, mul_one, mul_pow,
          ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_natCast]
        ring
      rw [hp, complexMomentFunctional_monomial]

theorem rowPolynomial_norm_le_variation (u : ℕ → ℂ) (N : ℕ) (z : ℂ)
    (hz : ‖z‖ ≤ 1) : ‖rowPolynomial u N z‖ ≤ complexRowVariation u N := by
  unfold rowPolynomial complexRowVariation
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  rw [norm_mul, norm_pow]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (pow_le_one₀ (norm_nonneg z) hz) (norm_nonneg (complexBernsteinCell u N j))

theorem diagonalCell_eq (u : ℕ → ℂ) (N : ℕ) :
    complexBernsteinCell u N N = u N := by
  simp [complexBernsteinCell]

theorem moment_norm_le_variation (u : ℕ → ℂ) (N : ℕ) :
    ‖u N‖ ≤ complexRowVariation u N := by
  rw [← diagonalCell_eq u N]
  exact Finset.single_le_sum (fun j _ => norm_nonneg (complexBernsteinCell u N j))
    (Finset.mem_range.mpr (Nat.lt_succ_self N))

theorem binomialTransform_subexp (u : ℕ → ℂ) (z : ℂ) (hz : ‖z‖ ≤ 1)
    (h : ComplexRowSubexponential u) : Subexponential (fun N => binomialTransform u N z) := by
  intro b hb
  obtain ⟨C, hC, hbound⟩ := h b hb
  refine ⟨C, hC, fun N => ?_⟩
  rw [← COMPLEX_BERNSTEIN_ROW_POLYNOMIAL]
  exact (rowPolynomial_norm_le_variation u N z hz).trans (hbound N)

def chartSeries (u : ℕ → ℂ) (z : ℂ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fun N => binomialTransform u N z)

def chartGeneratingFunction (u : ℕ → ℂ) (z : ℂ) : ℂ → ℂ :=
  (chartSeries u z).sum

theorem chartGeneratingFunction_eq_tsum (u : ℕ → ℂ) (z t : ℂ) :
    chartGeneratingFunction u z t = ∑' N, binomialTransform u N z * t ^ N := by
  unfold chartGeneratingFunction chartSeries FormalMultilinearSeries.sum
  apply tsum_congr
  intro N
  simp [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-- Subexponential row growth implies a Taylor radius of at least one.
No normal-family assumption is introduced. -/
theorem CHART_SERIES_RADIUS_GE_ONE (u : ℕ → ℂ) (z : ℂ) (hz : ‖z‖ ≤ 1)
    (h : ComplexRowSubexponential u) : 1 ≤ (chartSeries u z).radius := by
  apply ENNReal.le_of_forall_nnreal_lt
  intro r hr
  by_cases hr0 : r = 0
  · simp [hr0]
  have hrR : (r : ℝ) < 1 := by exact_mod_cast hr
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast pos_of_ne_zero hr0
  let b : ℝ := ((r : ℝ) + 1) / (2 * (r : ℝ))
  have hb : 1 < b := by
    dsimp [b]
    apply (lt_div_iff₀ (by positivity : 0 < 2 * (r : ℝ))).2
    linarith
  have hbr : b * (r : ℝ) ≤ 1 := by
    dsimp [b]
    have he : (((r : ℝ) + 1) / (2 * (r : ℝ))) * (r : ℝ) =
        ((r : ℝ) + 1) / 2 := by field_simp [hrpos.ne'] <;> ring
    rw [he]
    linarith
  obtain ⟨C, hC, hbound⟩ := binomialTransform_subexp u z hz h b hb
  apply (chartSeries u z).le_radius_of_bound C
  intro N
  change ‖FormalMultilinearSeries.ofScalars ℂ
    (fun n => binomialTransform u n z) N‖ * (r : ℝ) ^ N ≤ C
  rw [FormalMultilinearSeries.ofScalars_norm]
  calc
    _ ≤ (C * b ^ N) * (r : ℝ) ^ N :=
      mul_le_mul_of_nonneg_right (hbound N) (pow_nonneg hrpos.le _)
    _ = C * (b * (r : ℝ)) ^ N := by rw [mul_pow]; ring
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left
      (pow_le_one₀ (mul_nonneg (by linarith) hrpos.le) hbr) hC
    _ = C := mul_one _

def unitDisk : Set ℂ := Metric.ball 0 1

theorem CHART_GENERATING_FUNCTION_ANALYTIC
    (u : ℕ → ℂ) (z : ℂ) (hz : ‖z‖ ≤ 1) (h : ComplexRowSubexponential u) :
    AnalyticOnNhd ℂ (chartGeneratingFunction u z) unitDisk := by
  intro t ht
  apply (chartSeries u z).analyticOnNhd
  have ht' : ‖t‖ < 1 := by simpa [unitDisk, Metric.mem_ball, dist_zero_right] using ht
  apply Metric.eball_subset_eball (CHART_SERIES_RADIUS_GE_ONE u z hz h)
  simpa [Metric.mem_eball, edist_eq_enorm_sub, sub_zero, enorm_eq_nnnorm] using
    (show (‖t‖₊ : ℝ≥0∞) < 1 by exact_mod_cast ht')

/-- The inverse chart y=(1-z)t/(kappa(1-t)). -/
def inverseBinomialChart (κ : ℝ) (z t : ℂ) : ℂ :=
  (1 - z) * t / ((κ : ℂ) * (1 - t))

/-- The sole remaining analytic readout is the local binomial generating
identity for the literal normalized derivatives. It is not a new axiom:
an inhabitant must be constructed. On paper it follows by absolute double
summation, using the negative binomial generating formula. -/
def ActualBinomialOriginReadout (κ : ℝ) (Θ : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 1 →
    chartGeneratingFunction (actualNormalizedComplexMoment κ Θ) z =ᶠ[𝓝 (0 : ℂ)]
      fun t => ((κ : ℂ) * (1 - t))⁻¹ *
        actualThetaLogDerivative Θ (inverseBinomialChart κ z t)

/-- The exact absolute-summation intermediate for a fixed chart point.
The remaining local summability proof is separate, not a GRH assertion. -/
def pairBinomialTerm (u : ℕ → ℂ) (z t : ℂ) (p : ℕ × ℕ) : ℂ :=
  ((p.1 + p.2).choose p.1 : ℂ) * (z - 1) ^ p.1 * u p.1 * t ^ (p.1 + p.2)

theorem PAIR_BINOMIAL_TERM_SUMMABLE
    (u : ℕ → ℂ) (z t : ℂ) (hz : ‖z‖ ≤ 1)
    (ht : ‖t‖ < 1 / 16) (h : ComplexRowSubexponential u) :
    Summable (pairBinomialTerm u z t) := by
  obtain ⟨C, hC, hbound⟩ := h 2 (by norm_num)
  have hu : ∀ n : ℕ, ‖u n‖ ≤ C * 2 ^ n :=
    fun n => (moment_norm_le_variation u n).trans (hbound n)
  have hz' : ‖z - 1‖ ≤ 2 := by
    have hh := norm_sub_le z (1 : ℂ)
    rw [norm_one] at hh
    linarith
  have h1 : Summable (fun n : ℕ => (8 * ‖t‖) ^ n) :=
    summable_geometric_of_norm_lt_one (by
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ 8 * ‖t‖)]
      linarith)
  have h2 : Summable (fun n : ℕ => (2 * ‖t‖) ^ n) :=
    summable_geometric_of_norm_lt_one (by
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ 2 * ‖t‖)]
      linarith)
  have hs : Summable (fun p : ℕ × ℕ =>
      (8 * ‖t‖) ^ p.1 * (2 * ‖t‖) ^ p.2) :=
    h1.mul_of_nonneg h2 (fun n => pow_nonneg (by positivity) _)
      (fun n => pow_nonneg (by positivity) _)
  apply (hs.mul_left C).of_norm_bounded
  intro p
  have hn : (p.1 + p.2).choose p.1 ≤ 2 ^ (p.1 + p.2) := by
    rw [← Nat.sum_range_choose]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  have hchoose : ((p.1 + p.2).choose p.1 : ℝ) ≤ 2 ^ (p.1 + p.2) := by
    exact_mod_cast hn
  unfold pairBinomialTerm
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
  calc
    _ ≤ 2 ^ (p.1 + p.2) * 2 ^ p.1 * (C * 2 ^ p.1) * ‖t‖ ^ (p.1 + p.2) := by
      gcongr
      exact pow_le_pow_left₀ (norm_nonneg _) hz' _
    _ = C * ((8 * ‖t‖) ^ p.1 * (2 * ‖t‖) ^ p.2) := by
      rw [pow_add, pow_add, mul_pow, mul_pow,
        show (8 : ℝ) = 2 * 2 * 2 by norm_num, mul_pow, mul_pow]
      ring

/-- Exact regrouping identity for the absolutely summable double series.
This is isolated so the actual origin readout can be proved without
an independent analytic-continuation assumption. -/
theorem BINOMIAL_SERIES_TSUM
    (u : ℕ → ℂ) (z t : ℂ) (ht : ‖t‖ < 1)
    (hs : Summable (pairBinomialTerm u z t)) :
    chartGeneratingFunction u z t =
      (1 - t)⁻¹ * ∑' n, u n * (((z - 1) * t) / (1 - t)) ^ n := by
  have hne : 1 - t ≠ 0 := by
    intro he
    have hh : t = 1 := (sub_eq_zero.mp he).symm
    simpa [hh] using ht
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (α := ℕ)
  have hsig : Summable (fun p : Σ n : ℕ, Finset.antidiagonal n =>
      pairBinomialTerm u z t p.2) := by
    apply e.summable_iff.mpr
    exact hs
  calc
    chartGeneratingFunction u z t =
        ∑' N, ∑ p ∈ Finset.antidiagonal N, pairBinomialTerm u z t p := by
      rw [chartGeneratingFunction_eq_tsum]
      apply tsum_congr
      intro N
      unfold binomialTransform
      rw [Finset.sum_mul, Nat.sum_antidiagonal_eq_sum_range_succ]
      apply Finset.sum_congr rfl
      intro n hn
      have hN : n ≤ N := by omega
      simp only [pairBinomialTerm, Nat.add_sub_of_le hN]
    _ = ∑' p : Σ n : ℕ, Finset.antidiagonal n, pairBinomialTerm u z t p.2 := by
      rw [hsig.tsum_sigma' (fun n => (hasSum_fintype _).summable)]
      apply tsum_congr
      intro n
      rw [tsum_fintype, Finset.sum_finset_coe]
    _ = ∑' p : ℕ × ℕ, pairBinomialTerm u z t p := by
      exact e.tsum_eq _
    _ = ∑' n : ℕ, ∑' m : ℕ, pairBinomialTerm u z t (n,m) :=
      hs.tsum_prod
    _ = ∑' n : ℕ, (1 - t)⁻¹ * (u n * (((z - 1) * t) / (1 - t)) ^ n) := by
      apply tsum_congr
      intro n
      have hp := (hasSum_choose_mul_geometric_of_norm_lt_one n ht).mul_left
        ((z - 1) ^ n * u n * t ^ n)
      have he :
          (fun m : ℕ => ((z - 1) ^ n * u n * t ^ n) *
            (((m + n).choose n : ℂ) * t ^ m)) =
            fun m => pairBinomialTerm u z t (n,m) := by
        funext m
        unfold pairBinomialTerm
        simp only [Nat.add_comm m n, pow_add]
        ring
      rw [he] at hp
      rw [hp.tsum_eq, div_pow, pow_succ]
      field_simp [hne] <;> ring
    _ = _ := tsum_mul_left

/-- Rational unit circle parameter for a=1-z. These charts suffice for
the entire slit plane; no choice of argument or complex square root. -/
def arcShift (h : ℝ) : ℂ :=
  ⟨2 / (1 + h ^ 2), 2 * h / (1 + h ^ 2)⟩

theorem arcShift_ne_zero (h : ℝ) : arcShift h ≠ 0 := by
  intro he
  have hr := congrArg Complex.re he
  change 2 / (1 + h ^ 2) = 0 at hr
  have hp : 0 < 2 / (1 + h ^ 2) := by positivity
  linarith

theorem arcShift_unit_phase (h : ℝ) : ‖1 - arcShift h‖ = 1 := by
  have hd : 1 + h ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hh : Complex.normSq (1 - arcShift h) = 1 := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, arcShift]
    field_simp [hd] <;> ring
  rw [Complex.norm_def, hh, Real.sqrt_one]

theorem arcShift_norm_gap (x : ℂ) (h : ℝ) :
    ‖x + arcShift h‖ ^ 2 - ‖x‖ ^ 2 =
      (4 / (1 + h ^ 2)) * (1 + x.re + h * x.im) := by
  rw [Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, arcShift]
  field_simp [show 1 + h ^ 2 ≠ 0 by positivity] <;> ring

/-- A point outside the slit admits one of the disk charts. The phase is
on the unit circle, and a nonzero shift is guaranteed. -/
theorem SLIT_POINT_HAS_BINOMIAL_CHART (x : ℂ)
    (hx : -1 < x.re ∨ x.im ≠ 0) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧ z ≠ 1 ∧ ‖x‖ < ‖x + (1 - z)‖ := by
  obtain ⟨h, hh⟩ : ∃ h : ℝ, 0 < 1 + x.re + h * x.im := by
    rcases hx with hr | hi
    · exact ⟨0, by linarith⟩
    · refine ⟨-x.re / x.im, ?_⟩
      have he : (-x.re / x.im) * x.im = -x.re := by
        field_simp [hi]
      rw [he]
      linarith
  let z : ℂ := 1 - arcShift h
  have ha : 1 - z = arcShift h := by dsimp [z]; ring
  refine ⟨z, (arcShift_unit_phase h).le, ?_, ?_⟩
  · intro he
    have hz : 1 - z = 0 := by rw [he, sub_self]
    exact arcShift_ne_zero h (ha.symm.trans hz)
  · rw [ha]
    have hgap := arcShift_norm_gap x h
    have hp : 0 < (4 / (1 + h ^ 2)) * (1 + x.re + h * x.im) :=
      mul_pos (by positivity) hh
    by_contra hn
    have hs := pow_le_pow_left₀ (norm_nonneg (x + arcShift h))
      (le_of_not_gt hn) 2
    linarith

theorem slit_point_inverse_chart (κ : ℝ) (hκ : 0 < κ) (y : ℂ)
    (hy : -(κ⁻¹) < y.re ∨ y.im ≠ 0) :
    ∃ z t : ℂ, ‖z‖ ≤ 1 ∧ z ≠ 1 ∧ t ∈ unitDisk ∧
      inverseBinomialChart κ z t = y := by
  let x : ℂ := (κ : ℂ) * y
  have hx : -1 < x.re ∨ x.im ≠ 0 := by
    rcases hy with hr | hi
    · left
      have hm := mul_lt_mul_of_pos_left hr hκ
      rw [mul_neg, mul_inv_cancel₀ hκ.ne'] at hm
      simpa [x, Complex.mul_re] using hm
    · right
      have hm : κ * y.im ≠ 0 := mul_ne_zero hκ.ne' hi
      simpa [x, Complex.mul_im] using hm
  obtain ⟨z, hz, hz1, hgap⟩ := SLIT_POINT_HAS_BINOMIAL_CHART x hx
  let t : ℂ := x / (x + (1 - z))
  have hden : x + (1 - z) ≠ 0 :=
    norm_pos_iff.mp ((norm_nonneg x).trans_lt hgap)
  have ht : ‖t‖ < 1 := by
    dsimp [t]
    rw [norm_div]
    exact (div_lt_one (norm_pos_iff.mpr hden)).2 hgap
  have ht1 : 1 - t ≠ 0 := by
    intro he
    have hh : t = 1 := (sub_eq_zero.mp he).symm
    simpa [hh] using ht
  have hk : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  have ha : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
  have h1 : 1 - t = (1 - z) / (x + (1 - z)) := by
    dsimp [t]
    field_simp [hden] <;> ring
  refine ⟨z, t, hz, hz1, ?_, ?_⟩
  · simpa [unitDisk, Metric.mem_ball, dist_zero_right] using ht
  · unfold inverseBinomialChart
    rw [h1]
    dsimp [t, x] at *
    field_simp [hden, hk, ha] <;> ring

/-- A general analytic ODE on the open unit disk excludes a zero if
the function is nonzero at the origin. This is the same finite-order
argument as the already checked AHVRPNT receiver. -/
theorem DISK_ANALYTIC_ODE_ZERO_EXCLUSION
    (F G : ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ F unitDisk)
    (hG : AnalyticOnNhd ℂ G unitDisk) (h0 : F 0 ≠ 0)
    (hgerm : deriv F =ᶠ[𝓝 (0 : ℂ)] G * F) :
    ∀ t ∈ unitDisk, F t ≠ 0 := by
  have hp : IsPreconnected unitDisk := (convex_ball (0 : ℂ) 1).isPreconnected
  have ho : IsOpen unitDisk := Metric.isOpen_ball
  have hzero : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  have hd : AnalyticOnNhd ℂ (deriv F) unitDisk :=
    fun t ht => (hF t ht).deriv
  have heq := hd.eqOn_of_preconnected_of_eventuallyEq
    (hG.mul hF) hp hzero hgerm
  intro t ht hz
  have hlocal : G * F =ᶠ[𝓝 t] deriv F :=
    Filter.eventually_of_mem (ho.mem_nhds ht) (fun v hv => (heq hv).symm)
  have hOrd := analyticOrderAt_congr hlocal
  have hdrop : analyticOrderAt (deriv F) t + 1 = analyticOrderAt F t := by
    simpa only [hz, sub_zero] using (hF t ht).analyticOrderAt_deriv_add_one
  rw [← hOrd, analyticOrderAt_mul (hG t ht) (hF t ht)] at hdrop
  have hfFinite : analyticOrderAt F t ≠ ⊤ := by
    intro htop
    exact h0 ((hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero hp ht
      (analyticOrderAt_eq_top.mp htop)) hzero)
  have hgFinite : analyticOrderAt G t ≠ ⊤ := by
    intro htop
    have htop' : (⊤ : ℕ∞) = analyticOrderAt F t := by simpa [htop] using hdrop
    exact hfFinite htop'.symm
  have hsFinite : analyticOrderAt G t + analyticOrderAt F t ≠ ⊤ := by
    intro htop
    exact (ENat.add_eq_top.mp htop).elim hgFinite hfFinite
  have hn := congrArg ENat.toNat hdrop
  rw [ENat.toNat_add hsFinite (by simp : (1 : ℕ∞) ≠ ⊤),
    ENat.toNat_add hgFinite hfFinite] at hn
  change (analyticOrderAt G t).toNat + (analyticOrderAt F t).toNat + 1 =
    (analyticOrderAt F t).toNat at hn
  omega

private theorem disk_one_sub_ne_zero {t : ℂ} (ht : t ∈ unitDisk) : 1 - t ≠ 0 := by
  intro he
  have h : t = 1 := (sub_eq_zero.mp he).symm
  simpa [unitDisk, h, Metric.mem_ball, dist_zero_right] using ht

theorem inverseBinomialChart_analytic (κ : ℝ) (z : ℂ) (hκ : 0 < κ) :
    AnalyticOnNhd ℂ (inverseBinomialChart κ z) unitDisk := by
  intro t ht
  unfold inverseBinomialChart
  have hk : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  exact (analyticAt_const.mul analyticAt_id).div
    (analyticAt_const.mul (analyticAt_const.sub analyticAt_id))
    (mul_ne_zero hk (disk_one_sub_ne_zero ht))

private theorem inverseBinomialChart_derivative (κ : ℝ) (z t : ℂ)
    (hκ : 0 < κ) (ht : t ∈ unitDisk) :
    HasDerivAt (inverseBinomialChart κ z)
      ((1 - z) / ((κ : ℂ) * (1 - t) ^ 2)) t := by
  have hk : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  have ht1 := disk_one_sub_ne_zero ht
  have hnum : HasDerivAt (fun v : ℂ => (1 - z) * v) (1 - z) t := by
    simpa only [mul_one] using (hasDerivAt_id t).const_mul (1 - z)
  have hden : HasDerivAt (fun v : ℂ => (κ : ℂ) * (1 - v)) (-(κ : ℂ)) t := by
    simpa only [zero_sub, mul_neg, mul_one] using
      ((hasDerivAt_const t (1 : ℂ)).sub (hasDerivAt_id t)).const_mul (κ : ℂ)
  have hh := hnum.div hden (mul_ne_zero hk ht1)
  apply hh.congr_deriv
  field_simp [hk, ht1] <;> ring

/-- The actual local readout plus row subexponential growth gives a
holomorphic ODE for the pulled-back squared completion on the disk. -/
theorem CHART_ZERO_EXCLUSION_OF_BINOMIAL_GERM
    (κ : ℝ) (Θ : ℂ → ℂ) (hκ : 0 < κ)
    (hΘ : Differentiable ℂ Θ) (h0 : Θ 0 ≠ 0)
    (hgrowth : ComplexRowSubexponential (actualNormalizedComplexMoment κ Θ))
    (hread : ActualBinomialOriginReadout κ Θ)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) :
    ∀ t ∈ unitDisk, Θ (inverseBinomialChart κ z t) ≠ 0 := by
  let F : ℂ → ℂ := fun t => Θ (inverseBinomialChart κ z t)
  let B := chartGeneratingFunction (actualNormalizedComplexMoment κ Θ) z
  let G : ℂ → ℂ := fun t => (1 - z) / (1 - t) * B t
  have hC := inverseBinomialChart_analytic κ z hκ
  have hF : AnalyticOnNhd ℂ F unitDisk :=
    fun t ht => (hΘ.analyticAt _).comp (hC t ht)
  have hB := CHART_GENERATING_FUNCTION_ANALYTIC
    (actualNormalizedComplexMoment κ Θ) z hz hgrowth
  have hG : AnalyticOnNhd ℂ G unitDisk := by
    intro t ht
    exact (analyticAt_const.div (analyticAt_const.sub analyticAt_id)
      (disk_one_sub_ne_zero ht)).mul (hB t ht)
  have hF0 : F 0 ≠ 0 := by simpa [F, inverseBinomialChart] using h0
  have h00 : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  have hopen : IsOpen unitDisk := Metric.isOpen_ball
  have hcont : ContinuousAt F 0 := (hF 0 h00).continuousAt
  have hne : ∀ᶠ t : ℂ in 𝓝 0, F t ≠ 0 := by
    have hn : {v : ℂ | v ≠ 0} ∈ 𝓝 (F 0) :=
      (isClosed_singleton : IsClosed ({0} : Set ℂ)).isOpen_compl.mem_nhds hF0
    exact hcont.eventually hn
  have hgerm : deriv F =ᶠ[𝓝 (0 : ℂ)] G * F := by
    filter_upwards [hread z hz hz1, hne, hopen.mem_nhds h00] with t hb hft ht
    have hk : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
    have hden := disk_one_sub_ne_zero ht
    have hD := ((hΘ (inverseBinomialChart κ z t)).hasDerivAt.comp t
      (inverseBinomialChart_derivative κ z t hκ ht)).deriv
    change deriv F t = G t * F t
    rw [show deriv F t =
      deriv Θ (inverseBinomialChart κ z t) *
        ((1 - z) / ((κ : ℂ) * (1 - t) ^ 2)) from hD]
    change B t = ((κ : ℂ) * (1 - t))⁻¹ *
      (deriv Θ (inverseBinomialChart κ z t) /
        Θ (inverseBinomialChart κ z t)) at hb
    dsimp [G]
    rw [hb]
    dsimp [F] at hft ⊢
    field_simp [hk, hden, hft] <;> ring
  exact DISK_ANALYTIC_ODE_ZERO_EXCLUSION F G hF hG hF0 hgerm

theorem HVR_SUBEXP_EXCLUDES_SLIT_DOMAIN_ZEROS
    (κ : ℝ) (Θ : ℂ → ℂ) (hκ : 0 < κ)
    (hΘ : Differentiable ℂ Θ) (h0 : Θ 0 ≠ 0)
    (hgrowth : ComplexRowSubexponential (actualNormalizedComplexMoment κ Θ))
    (hread : ActualBinomialOriginReadout κ Θ) :
    ∀ y : ℂ, (-(κ⁻¹) < y.re ∨ y.im ≠ 0) → Θ y ≠ 0 := by
  intro y hy
  obtain ⟨z, t, hz, hz1, ht, he⟩ := slit_point_inverse_chart κ hκ y hy
  rw [← he]
  exact CHART_ZERO_EXCLUSION_OF_BINOMIAL_GERM κ Θ hκ hΘ h0 hgrowth hread z hz hz1 t ht

/-- The conditional receiver does not require the prior HVR probability
measure, variation-one, moment reality, or an automorphic HVR endpoint. -/
theorem SQUARED_COMPLETION_ZERO_LINE_OF_HVR_SUBEXP
    (F Θ : ℂ → ℂ) (m : ℕ) (κ : ℝ) (hκ : 0 < κ)
    (hΘ : Differentiable ℂ Θ) (h0 : Θ 0 ≠ 0)
    (hSquare : ∀ s, F s = (s - (1 / 2 : ℂ)) ^ (2 * m) *
      Θ ((s - (1 / 2 : ℂ)) ^ 2))
    (hgrowth : ComplexRowSubexponential (actualNormalizedComplexMoment κ Θ))
    (hread : ActualBinomialOriginReadout κ Θ) :
    ∀ s : ℂ, F s = 0 → s.re = (1 : ℝ) / 2 := by
  intro s hs
  by_contra hbad
  have hy := centeredSquare_mem_domain_of_offline κ hκ s hbad
  have hy' := (STIELTJES_DOMAIN_IFF κ hκ _).mp hy
  have hn := HVR_SUBEXP_EXCLUDES_SLIT_DOMAIN_ZEROS κ Θ hκ hΘ h0 hgrowth hread _ hy'
  have hs0 : s - (1 / 2 : ℂ) ≠ 0 := by
    intro he
    have hh := congrArg Complex.re (sub_eq_zero.mp he)
    norm_num at hh
    exact hbad hh
  rw [hSquare s] at hs
  exact (mul_ne_zero (pow_ne_zero _ hs0) hn) hs

structure ActualSubexpSquareData (A : AutomorphicData) (C : CompletedData A) where
  theta : A.Datum → ℂ → ℂ
  centralOrder : A.Datum → ℕ
  scale : A.Datum → ℝ
  scalePos : ∀ D, 0 < scale D
  thetaEntire : ∀ D, Differentiable ℂ (theta D)
  thetaOriginNonzero : ∀ D, theta D 0 ≠ 0
  exactSquare : ∀ D s, C.completion D s =
    (s - (1 / 2 : ℂ)) ^ (2 * centralOrder D) * theta D ((s - (1 / 2 : ℂ)) ^ 2)

theorem GRAND_RH_ON_FROM_ACTUAL_COMPLEX_ROW_SUBEXP
    (A : AutomorphicData) (C : CompletedData A) (U : CompletedAutomorphicUniverse)
    (coverage : GermPairZeroCoverage C U) (S : ActualSubexpSquareData A C)
    (hgrowth : ∀ D, ComplexRowSubexponential
      (actualNormalizedComplexMoment (S.scale D) (S.theta D)))
    (hread : ∀ D, ActualBinomialOriginReadout (S.scale D) (S.theta D)) :
    GRAND_RH_COMPLETED_ON U := by
  intro K n hn π ρ hz
  let D := coverage.encode K n hn π
  exact SQUARED_COMPLETION_ZERO_LINE_OF_HVR_SUBEXP
    (C.completion D) (S.theta D) (S.centralOrder D) (S.scale D) (S.scalePos D)
    (S.thetaEntire D) (S.thetaOriginNonzero D) (S.exactSquare D)
    (hgrowth D) (hread D) ρ (coverage.preserveZero K n hn π ρ hz)

#print axioms COMPLEX_BERNSTEIN_ROW_POLYNOMIAL
#print axioms CHART_SERIES_RADIUS_GE_ONE
#print axioms PAIR_BINOMIAL_TERM_SUMMABLE
#print axioms BINOMIAL_SERIES_TSUM
#print axioms SLIT_POINT_HAS_BINOMIAL_CHART
#print axioms DISK_ANALYTIC_ODE_ZERO_EXCLUSION
#print axioms GRAND_RH_ON_FROM_ACTUAL_COMPLEX_ROW_SUBEXP

end LanglandsAssembly.GrandRHHVRSubexponentialCharts
