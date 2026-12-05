import LanglandsAssembly.GrandRHWeightedL2PrimeMomentReceiving
import LanglandsAssembly.NativeEndpoints

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory
open scoped Topology BigOperators

namespace LanglandsAssembly.GrandRHHVRCayleyPolynomialReadout

open GrandRHArithmeticSkeleton
open GrandRHAxiomTransport
open GrandRHNativeCircle
open GrandRHPrimeTail
open GrandRHWeightedL2PrimeMomentReceiving

/-!
# HVR squared-resolvent to prime-Cayley polynomial readout

The historical squared-coordinate HVR resolvent is kappa * integral
(1 + kappa * q * y)^(-1) d sigma. Use y = (s - 1/2)^2 and the existing
primeCayley, with center s = 3. Thus y(w) = (25/4) * ((1+w)/(1-w))^2.

Put c = (25/4)*kappa*q, r = c/(1+c), and choose the unit phase
zeta = 1 - 2*r + 2*i*sqrt(r*(1-r)).
The transformed logarithmic derivative has the coefficient kernel

  25*kappa/(1+c) * norm(sum_{j=0}^k zeta^j)^2.

Unlike an equality to one raw Bernstein moment, this natural readout has
quadratic rather than necessarily bounded growth. The historical HVR
probability measure suffices for the bound.

The actual completed-function germ, its Taylor coefficient identification,
and the completion multiplier identity are explicit external conditions.
This module introduces no axioms and does not populate automorphic HVR
endpoints from the principal endpoint. The receiver can also use completed
dual-pair products via an exact zero-preserving coverage map.
-/

/-- Scalar rational identity for the change from the squared coordinate to
the prime-Cayley disk. -/
theorem SQUARED_CAYLEY_DENOMINATOR (c w : ℂ)
    (hc : 1 + c ≠ 0) (hw : 1 - w ≠ 0) :
    (1 + c * ((1 + w) / (1 - w)) ^ 2) * (1 - w) ^ 2 =
      (1 + c) * (1 - 2 * (1 - 2 * (c / (1 + c))) * w + w ^ 2) := by
  field_simp [hc, hw] <;> ring

def shiftScale (H : HVRPositiveResolvent) (q : ℝ) : ℝ :=
  (25 / 4 : ℝ) * H.actualKappa * q

def shiftedParameter (H : HVRPositiveResolvent) (q : ℝ) : ℝ :=
  shiftScale H q / (1 + shiftScale H q)

theorem shiftScale_nonneg (H : HVRPositiveResolvent) {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ shiftScale H q := by
  unfold shiftScale
  positivity [H.actualKappa_pos]

theorem shiftedParameter_unitInterval (H : HVRPositiveResolvent)
    {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ shiftedParameter H q ∧ shiftedParameter H q ≤ 1 := by
  have hc := shiftScale_nonneg H hq
  have hd : 0 < 1 + shiftScale H q := by linarith
  unfold shiftedParameter
  exact ⟨div_nonneg hc hd.le, (div_le_iff₀ hd).mpr (by linarith)⟩

def cayleyPhase (H : HVRPositiveResolvent) (q : ℝ) : ℂ :=
  ⟨1 - 2 * shiftedParameter H q,
    2 * Real.sqrt (shiftedParameter H q * (1 - shiftedParameter H q))⟩

/-- The actual phase of the shifted positive resolvent is on the unit circle. -/
theorem cayleyPhase_norm_one (H : HVRPositiveResolvent)
    {q : ℝ} (hq : 0 ≤ q) :
    ‖cayleyPhase H q‖ = 1 := by
  let r := shiftedParameter H q
  obtain ⟨hr0, hr1⟩ := shiftedParameter_unitInterval H hq
  have hp : 0 ≤ r * (1 - r) := mul_nonneg hr0 (sub_nonneg.mpr hr1)
  have hs := Real.sq_sqrt hp
  have hn : Complex.normSq (cayleyPhase H q) = 1 := by
    change (1 - 2 * r) * (1 - 2 * r) +
      (2 * Real.sqrt (r * (1 - r))) * (2 * Real.sqrt (r * (1 - r))) = 1
    nlinarith only [hs]
  rw [Complex.norm_def, hn, Real.sqrt_one]

def cayleyGeometric (z : ℂ) (k : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (k + 1), z ^ j

/-- Pointwise quadratic bound, including both endpoints of the phase arc. -/
theorem CAYLEY_GEOMETRIC_SQUARE_BOUND (z : ℂ) (hz : ‖z‖ = 1) (k : ℕ) :
    ‖cayleyGeometric z k‖ ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := by
  have h : ‖cayleyGeometric z k‖ ≤ (k : ℝ) + 1 := by
    unfold cayleyGeometric
    calc
      _ ≤ ∑ j ∈ Finset.range (k + 1), ‖z ^ j‖ := norm_sum_le _ _
      _ = _ := by simp [norm_pow, hz, Nat.cast_add]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

def cayleyDensity (H : HVRPositiveResolvent) (k : ℕ) (q : ℝ) : ℝ :=
  ‖cayleyGeometric (cayleyPhase H q) k‖ ^ 2 / (1 + shiftScale H q)

def hvrCayleyCoefficient (H : HVRPositiveResolvent) (k : ℕ) : ℝ :=
  25 * H.actualKappa * (∫ q : ℝ, cayleyDensity H k q ∂H.sigma)

theorem cayleyDensity_bounds (H : HVRPositiveResolvent)
    (k : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ cayleyDensity H k q ∧
      cayleyDensity H k q ≤ ((k : ℝ) + 1) ^ 2 := by
  have hc := shiftScale_nonneg H hq
  have hd : 0 < 1 + shiftScale H q := by linarith
  have hn := CAYLEY_GEOMETRIC_SQUARE_BOUND
    (cayleyPhase H q) (cayleyPhase_norm_one H hq) k
  unfold cayleyDensity
  refine ⟨div_nonneg (sq_nonneg _) hd.le, (div_le_iff₀ hd).mpr ?_⟩
  calc
    _ ≤ ((k : ℝ) + 1) ^ 2 := hn
    _ = ((k : ℝ) + 1) ^ 2 * 1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

/-- Genuine HVR probability moments imply polynomial growth for the transformed
kernel, with the historical normalization kappa retained. -/
theorem HVR_CAYLEY_COEFFICIENT_BOUND (H : HVRPositiveResolvent) (k : ℕ) :
    0 ≤ hvrCayleyCoefficient H k ∧
      hvrCayleyCoefficient H k ≤ 25 * H.actualKappa * ((k : ℝ) + 1) ^ 2 := by
  letI : IsProbabilityMeasure H.sigma := H.probability
  have hs : Set.Icc (0 : ℝ) 1 ∈ ae H.sigma :=
    (mem_ae_iff_prob_eq_one (μ := H.sigma) measurableSet_Icc).2
      H.support_on_unit_interval
  have hae : ∀ᵐ q ∂H.sigma, q ∈ Set.Icc (0 : ℝ) 1 := hs
  have hn : ∀ᵐ q ∂H.sigma, 0 ≤ cayleyDensity H k q :=
    hae.mono (fun q hq => (cayleyDensity_bounds H k hq.1).1)
  have hl : ∀ᵐ q ∂H.sigma, cayleyDensity H k q ≤ ((k : ℝ) + 1) ^ 2 :=
    hae.mono (fun q hq => (cayleyDensity_bounds H k hq.1).2)
  have hI : (∫ q : ℝ, cayleyDensity H k q ∂H.sigma) ≤
      ∫ _ : ℝ, ((k : ℝ) + 1) ^ 2 ∂H.sigma :=
    integral_mono_of_nonneg hn (integrable_const _) hl
  have hI' : (∫ q : ℝ, cayleyDensity H k q ∂H.sigma) ≤ ((k : ℝ) + 1) ^ 2 := by
    simpa [integral_const, Measure.real, measure_univ] using hI
  have hk : 0 ≤ 25 * H.actualKappa := by positivity [H.actualKappa_pos]
  unfold hvrCayleyCoefficient
  exact ⟨mul_nonneg hk (integral_nonneg_of_ae hn), mul_le_mul_of_nonneg_left hI' hk⟩

private theorem one_le_base_pow (b : ℝ) (hb : 1 < b) (k : ℕ) :
    1 ≤ b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ]
      calc
        (1 : ℝ) ≤ b := hb.le
        _ = 1 * b := by ring
        _ ≤ b ^ k * b := mul_le_mul_of_nonneg_right ih (by linarith)

/-- A polynomial coefficient envelope implies the project's exact
base-b subexponential criterion. -/
theorem quadratic_bound_implies_subexponential (c : ℕ → ℂ) (K : ℝ)
    (hK : 0 ≤ K) (h : ∀ k, ‖c k‖ ≤ K * ((k : ℝ) + 1) ^ 2) :
    Subexponential c := by
  intro b hb
  have hb0 : 0 < b := by linarith
  have ht : Tendsto (fun k : ℕ => (k : ℝ) ^ 2 / b ^ k) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 2 hb
  obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le).mp
    (Metric.isBounded_range_of_tendsto _ ht)
  let M := max C 0
  have hM : 0 ≤ M := le_max_right _ _
  refine ⟨K * (2 * (M + 1)), by positivity, ?_⟩
  intro k
  have hk0 : 0 ≤ (k : ℝ) ^ 2 / b ^ k :=
    div_nonneg (sq_nonneg _) (pow_nonneg hb0.le _)
  have hk := hC _ ⟨k, rfl⟩
  rw [Real.norm_of_nonneg hk0] at hk
  have hk' : (k : ℝ) ^ 2 ≤ M * b ^ k :=
    (div_le_iff₀ (pow_pos hb0 k)).mp (hk.trans (le_max_left C 0))
  have hquad : ((k : ℝ) + 1) ^ 2 ≤ 2 * (M + 1) * b ^ k := by
    calc
      _ ≤ 2 * ((k : ℝ) ^ 2 + 1) := by nlinarith [sq_nonneg ((k : ℝ) - 1)]
      _ ≤ 2 * (M * b ^ k + b ^ k) :=
        mul_le_mul_of_nonneg_left (add_le_add hk' (one_le_base_pow b hb k)) (by norm_num)
      _ = _ := by ring
  exact (h k).trans (by
    calc
      _ ≤ K * (2 * (M + 1) * b ^ k) := mul_le_mul_of_nonneg_left hquad hK
      _ = _ := by ring)

theorem HVR_CAYLEY_COEFFICIENT_SUBEXP (H : HVRPositiveResolvent) :
    Subexponential (fun k => (hvrCayleyCoefficient H k : ℂ)) := by
  apply quadratic_bound_implies_subexponential _ (25 * H.actualKappa)
    (by positivity [H.actualKappa_pos])
  intro k
  obtain ⟨hn, hu⟩ := HVR_CAYLEY_COEFFICIENT_BOUND H k
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn] using hu

/-- Central zeros are removed before the origin HVR germ is formed.
Their contribution is the coefficient of 4*m/(1-w^2). -/
def centralCayleyCoefficient (m k : ℕ) : ℝ :=
  if Even k then 4 * (m : ℝ) else 0

theorem centralCayleyCoefficient_subexp (m : ℕ) :
    Subexponential (fun k => (centralCayleyCoefficient m k : ℂ)) := by
  intro b hb
  refine ⟨4 * (m : ℝ), by positivity, ?_⟩
  intro k
  have hm : 0 ≤ 4 * (m : ℝ) := by positivity
  have hupper : ‖(centralCayleyCoefficient m k : ℂ)‖ ≤ 4 * (m : ℝ) := by
    unfold centralCayleyCoefficient
    split_ifs <;> simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm, hm]
  exact hupper.trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_base_pow b hb k) hm)

private theorem subexp_add {a b : ℕ → ℂ}
    (ha : Subexponential a) (hb : Subexponential b) :
    Subexponential (fun k => a k + b k) := by
  intro r hr
  obtain ⟨C, hC, hCa⟩ := ha r hr
  obtain ⟨D, hD, hDb⟩ := hb r hr
  refine ⟨C + D, add_nonneg hC hD, ?_⟩
  intro k
  exact (norm_add_le _ _).trans (by
    rw [add_mul]
    exact add_le_add (hCa k) (hDb k))

private theorem subexp_neg {a : ℕ → ℂ} (ha : Subexponential a) :
    Subexponential (fun k => -a k) := by
  intro r hr
  obtain ⟨C, hC, hh⟩ := ha r hr
  exact ⟨C, hC, fun k => by simpa only [norm_neg] using hh k⟩

def squaredCoordinate (s : ℂ) : ℂ := (s - (1 / 2 : ℂ)) ^ 2

def positiveHVRResolvent (H : HVRPositiveResolvent) (y : ℂ) : ℂ :=
  (H.actualKappa : ℂ) *
    ∫ q : ℝ, (1 + (H.actualKappa : ℂ) * (q : ℂ) * y)⁻¹ ∂H.sigma

def multiplierTaylor (G : ℂ → ℂ) (k : ℕ) : ℂ :=
  iteratedDeriv k
    (fun w : ℂ => deriv (fun v : ℂ => G (primeCayley v)) w /
      G (primeCayley w)) 0 / (Nat.factorial k : ℂ)

def completedTaylor {A : AutomorphicData} (C : CompletedData A)
    (D : A.Datum) (k : ℕ) : ℂ :=
  multiplierTaylor (C.completion D) k

/-- Actual-function readout interface. The first four fields after the
endpoint enforce the squared-coordinate/center-zero normalization. The
Taylor readout fields are the analytic identities to formalize, not
asserted inhabitants. The multiplier is the real completion multiplier
of the regularized L, matched as a germ at the Euler anchor. -/
structure AutomorphicHVRCayleyReadout (A : AutomorphicData) (C : CompletedData A) where
  endpoint : A.Datum → HVRPositiveResolvent
  theta : A.Datum → ℂ → ℂ
  centralOrder : A.Datum → ℕ
  thetaEntire : ∀ D, Differentiable ℂ (theta D)
  thetaOriginNonzero : ∀ D, theta D 0 ≠ 0
  exactSquare : ∀ D s, C.completion D s =
    squaredCoordinate s ^ centralOrder D * theta D (squaredCoordinate s)
  actualGerm : ∀ D,
    (fun y : ℂ => deriv (theta D) y / theta D y) =ᶠ[𝓝 (0 : ℂ)]
      positiveHVRResolvent (endpoint D)
  completionMultiplier : A.Datum → ℂ → ℂ
  multiplierGerm : ∀ D, C.completion D =ᶠ[𝓝 (3 : ℂ)]
    (fun s => completionMultiplier D s * regularizedL A D s)
  multiplierGrowth : ∀ D, Subexponential (multiplierTaylor (completionMultiplier D))
  completedCoefficientReadout : ∀ D k, completedTaylor C D k =
    (hvrCayleyCoefficient (endpoint D) k : ℂ) +
      (centralCayleyCoefficient (centralOrder D) k : ℂ)
  factorCoefficientIdentity : ∀ D k, completedTaylor C D k =
    taylorCoefficient A D k + multiplierTaylor (completionMultiplier D) k

theorem HVR_CAYLEY_TAYLOR_SUBEXP
    (A : AutomorphicData) (C : CompletedData A) (L : AutomorphicHVRCayleyReadout A C)
    (D : A.Datum) :
    Subexponential (taylorCoefficient A D) := by
  have hc : Subexponential (completedTaylor C D) := by
    have hh := subexp_add (HVR_CAYLEY_COEFFICIENT_SUBEXP (L.endpoint D))
      (centralCayleyCoefficient_subexp (L.centralOrder D))
    intro b hb
    obtain ⟨K, hK, hbound⟩ := hh b hb
    exact ⟨K, hK, fun k => by
      rw [L.completedCoefficientReadout D k]
      exact hbound k⟩
  have ht := subexp_add hc (subexp_neg (L.multiplierGrowth D))
  intro b hb
  obtain ⟨K, hK, hbound⟩ := ht b hb
  refine ⟨K, hK, fun k => ?_⟩
  have he : completedTaylor C D k + -multiplierTaylor (L.completionMultiplier D) k =
      taylorCoefficient A D k := by
    rw [L.factorCoefficientIdentity D k]
    ring
  simpa only [he] using hbound k

/-- Use the existing prime-Laguerre tail, with no raw-cell equality. -/
theorem HVR_CAYLEY_FINITE_ARITHMETIC_BOUND
    (A : AutomorphicData) (C : CompletedData A) (L : AutomorphicHVRCayleyReadout A C)
    (tail : ExponentialTail A) : FiniteArithmeticBound A := by
  intro D
  exact (subexponential_iff_of_boundedDifference
    (boundedDifference_of_exponentialTail A tail D)).mp
      (HVR_CAYLEY_TAYLOR_SUBEXP A C L D)

theorem HVR_CAYLEY_WEIGHTED_L2
    (A : AutomorphicData) (C : CompletedData A) (L : AutomorphicHVRCayleyReadout A C)
    (tail : ExponentialTail A) : AutomorphicWeightedL2 A := by
  intro D
  exact (weightedL2_iff_subexponential (finitePrimeLaguerre A D)).mpr
    (HVR_CAYLEY_FINITE_ARITHMETIC_BOUND A C L tail D)

theorem GRAND_RH_COMPLETED_FROM_HVR_CAYLEY_POLYNOMIAL_READOUT
    (A : AutomorphicData) (C : CompletedData A) (U : CompletedAutomorphicUniverse)
    (coverage : ExactCompletedCoverage C U)
    (I : PrimeLaguerreIdentity A) (P : AbsolutePrimeMomentSummability A)
    (E : LaguerreTailEnvelope A) (obs : TaylorObstruction A)
    (L : AutomorphicHVRCayleyReadout A C) :
    GRAND_RH_COMPLETED_ON U :=
  GRAND_RH_COMPLETED_FROM_WEIGHTED_L2_AND_PRIME_MOMENT A C U coverage I P E obs
    (HVR_CAYLEY_WEIGHTED_L2 A C L (exponentialTail_of_primeMoment A I P E))

/-- For non-self-dual automorphic data use the completed dual pair instead
of falsely identifying its entire function with a single completed L.
Every original zero must survive in the paired completion. -/
structure CompletedPairZeroCoverage {A : AutomorphicData} (C : CompletedData A)
    (U : CompletedAutomorphicUniverse) where
  encode : ∀ (K : U.base.NumberField) (n : ℕ), 0 < n → U.base.Cuspidal K n → A.Datum
  preserveZero : ∀ (K : U.base.NumberField) (n : ℕ) (hn : 0 < n)
    (π : U.base.Cuspidal K n) (ρ : ℂ), U.completion K n π ρ = 0 →
      C.completion (encode K n hn π) ρ = 0

theorem GRAND_RH_COMPLETED_FROM_HVR_CAYLEY_PAIR_READOUT
    (A : AutomorphicData) (C : CompletedData A) (U : CompletedAutomorphicUniverse)
    (coverage : CompletedPairZeroCoverage C U)
    (I : PrimeLaguerreIdentity A) (P : AbsolutePrimeMomentSummability A)
    (E : LaguerreTailEnvelope A) (obs : TaylorObstruction A)
    (L : AutomorphicHVRCayleyReadout A C) :
    GRAND_RH_COMPLETED_ON U := by
  have ht := exponentialTail_of_primeMoment A I P E
  have h := completedRH_of_rightZeroFree A C
    (rightZeroFree_of_finiteArithmeticBound A ht obs
      (HVR_CAYLEY_FINITE_ARITHMETIC_BOUND A C L ht))
  intro K n hn π ρ hz
  exact h (coverage.encode K n hn π) ρ (coverage.preserveZero K n hn π ρ hz)

#print axioms SQUARED_CAYLEY_DENOMINATOR
#print axioms HVR_CAYLEY_COEFFICIENT_BOUND
#print axioms HVR_CAYLEY_TAYLOR_SUBEXP
#print axioms GRAND_RH_COMPLETED_FROM_HVR_CAYLEY_POLYNOMIAL_READOUT
#print axioms GRAND_RH_COMPLETED_FROM_HVR_CAYLEY_PAIR_READOUT

end LanglandsAssembly.GrandRHHVRCayleyPolynomialReadout
