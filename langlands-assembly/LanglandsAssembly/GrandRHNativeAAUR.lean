import LanglandsAssembly.GrandRHNativeDensity

set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators Topology Ring

namespace LanglandsAssembly
namespace GrandRHNativeAAUR

open GrandRHArithmeticSkeleton GrandRHAxiomTransport
  GrandRHFourierClosure GrandRHNativeCircle GrandRHNativeDensity

/-!
# Concrete arithmetic unitary resolvent (AAUR)

Multiplication by the circle coordinate acts on the actual complex L²
space of a positive finite circle measure. Its inverse is multiplication
by the conjugate coordinate. The operator geometric series gives a
resolvent on the open unit disk. All arithmetic hypotheses are explicit;
no new custom axioms or target assumption.
-/

abbrev CircleHilbert (μ : Measure ℂ) := Lp ℂ 2 μ

private theorem unitMultiplier_memLp (μ : Measure ℂ) (g : ℂ → ℂ)
    (hg : AEStronglyMeasurable g μ) (hu : ∀ᵐ z ∂μ, ‖g z‖ = 1)
    (f : CircleHilbert μ) :
    MemLp (fun z => g z * f z) 2 μ := by
  apply (Lp.memLp f).congr_norm (hg.mul (Lp.aestronglyMeasurable f))
  filter_upwards [hu] with z hz
  simp [norm_mul, hz]

def unitMultiplier (μ : Measure ℂ) (g : ℂ → ℂ)
    (hg : AEStronglyMeasurable g μ) (hu : ∀ᵐ z ∂μ, ‖g z‖ = 1)
    (f : CircleHilbert μ) : CircleHilbert μ :=
  (unitMultiplier_memLp μ g hg hu f).toLp (fun z => g z * f z)

theorem unitMultiplier_coe (μ : Measure ℂ) (g : ℂ → ℂ)
    (hg : AEStronglyMeasurable g μ) (hu : ∀ᵐ z ∂μ, ‖g z‖ = 1)
    (f : CircleHilbert μ) :
    ⇑(unitMultiplier μ g hg hu f) =ᵐ[μ] fun z => g z * f z :=
  MemLp.coeFn_toLp _

/-- A pointwise unit-modulus multiplier is a genuine linear isometry on L². -/
def unitMultiplierIsometry (μ : Measure ℂ) (g : ℂ → ℂ)
    (hg : AEStronglyMeasurable g μ) (hu : ∀ᵐ z ∂μ, ‖g z‖ = 1) :
    CircleHilbert μ →ₗᵢ[ℂ] CircleHilbert μ where
  toLinearMap :=
    { toFun := unitMultiplier μ g hg hu
      map_add' := by
        intro f h
        apply Lp.ext
        filter_upwards [unitMultiplier_coe μ g hg hu (f + h),
          Lp.coeFn_add f h,
          Lp.coeFn_add (unitMultiplier μ g hg hu f) (unitMultiplier μ g hg hu h),
          unitMultiplier_coe μ g hg hu f, unitMultiplier_coe μ g hg hu h]
          with z h1 h2 h3 h4 h5
        change (unitMultiplier μ g hg hu (f + h)) z = g z * (f + h) z at h1
        change (f + h) z = f z + h z at h2
        change (unitMultiplier μ g hg hu f + unitMultiplier μ g hg hu h) z =
          (unitMultiplier μ g hg hu f) z + (unitMultiplier μ g hg hu h) z at h3
        change (unitMultiplier μ g hg hu f) z = g z * f z at h4
        change (unitMultiplier μ g hg hu h) z = g z * h z at h5
        rw [h1, h2, h3, h4, h5, mul_add]
      map_smul' := by
        intro a f
        change unitMultiplier μ g hg hu (a • f) = a • unitMultiplier μ g hg hu f
        apply Lp.ext
        filter_upwards [unitMultiplier_coe μ g hg hu (a • f), Lp.coeFn_smul a f,
          Lp.coeFn_smul a (unitMultiplier μ g hg hu f),
          unitMultiplier_coe μ g hg hu f] with z h1 h2 h3 h4
        change (unitMultiplier μ g hg hu (a • f)) z = g z * (a • f) z at h1
        change (a • f) z = a * f z at h2
        change (a • unitMultiplier μ g hg hu f) z =
          a * (unitMultiplier μ g hg hu f) z at h3
        change (unitMultiplier μ g hg hu f) z = g z * f z at h4
        rw [h1, h2, h3, h4] <;> ring }
  norm_map' := by
    intro f
    change ‖unitMultiplier μ g hg hu f‖ = ‖f‖
    simp only [Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae
    filter_upwards [unitMultiplier_coe μ g hg hu f, hu] with z h1 h2
    rw [h1, norm_mul, h2, one_mul]

private theorem coordinate_aemeasurable (μ : Measure ℂ) :
    AEStronglyMeasurable (fun z : ℂ => z) μ :=
  continuous_id.aestronglyMeasurable

private theorem conjugate_aemeasurable (μ : Measure ℂ) :
    AEStronglyMeasurable (fun z : ℂ => star z) μ := by
  have hc : Continuous (fun z : ℂ => star z) := by fun_prop
  exact hc.aestronglyMeasurable

private theorem conjugate_onCircle (μ : Measure ℂ)
    (h : ∀ᵐ z ∂μ, ‖z‖ = 1) : ∀ᵐ z ∂μ, ‖star z‖ = 1 := by
  filter_upwards [h] with z hz
  simpa using hz

private theorem coordinate_mul_conjugate (z : ℂ) (hz : ‖z‖ = 1) :
    z * star z = 1 := by
  have hp : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    simpa only [Complex.star_def, Complex.sq_norm] using
      (Complex.normSq_eq_conj_mul_self (z := z)).symm
  rw [mul_comm, hp, hz]
  norm_num

def coordinateIsometry (μ : Measure ℂ) (h : ∀ᵐ z ∂μ, ‖z‖ = 1) :
    CircleHilbert μ →ₗᵢ[ℂ] CircleHilbert μ :=
  unitMultiplierIsometry μ (fun z => z) (coordinate_aemeasurable μ) h

def conjugateIsometry (μ : Measure ℂ) (h : ∀ᵐ z ∂μ, ‖z‖ = 1) :
    CircleHilbert μ →ₗᵢ[ℂ] CircleHilbert μ :=
  unitMultiplierIsometry μ (fun z => star z) (conjugate_aemeasurable μ)
    (conjugate_onCircle μ h)

theorem coordinateIsometry_coe (μ : Measure ℂ) (h : ∀ᵐ z ∂μ, ‖z‖ = 1)
    (f : CircleHilbert μ) :
    ⇑(coordinateIsometry μ h f) =ᵐ[μ] fun z => z * f z :=
  unitMultiplier_coe μ (fun z => z) (coordinate_aemeasurable μ) h f

theorem conjugateIsometry_coe (μ : Measure ℂ) (h : ∀ᵐ z ∂μ, ‖z‖ = 1)
    (f : CircleHilbert μ) :
    ⇑(conjugateIsometry μ h f) =ᵐ[μ] fun z => star z * f z :=
  unitMultiplier_coe μ (fun z => star z) (conjugate_aemeasurable μ)
    (conjugate_onCircle μ h) f

theorem coordinate_conjugate_cancel (μ : Measure ℂ)
    (h : ∀ᵐ z ∂μ, ‖z‖ = 1) (f : CircleHilbert μ) :
    coordinateIsometry μ h (conjugateIsometry μ h f) = f := by
  apply Lp.ext
  filter_upwards [coordinateIsometry_coe μ h (conjugateIsometry μ h f),
    conjugateIsometry_coe μ h f, h] with z h1 h2 hz
  rw [h1, h2, ← mul_assoc, coordinate_mul_conjugate z hz, one_mul]

/-- Multiplication by z is surjective, with explicit conjugate multiplier
as a right inverse. The resulting equivalence is a unitary operator. -/
def circleUnitary (μ : Measure ℂ) (h : ∀ᵐ z ∂μ, ‖z‖ = 1) :
    CircleHilbert μ ≃ₗᵢ[ℂ] CircleHilbert μ :=
  LinearIsometryEquiv.ofSurjective (coordinateIsometry μ h)
    (fun f => ⟨conjugateIsometry μ h f, coordinate_conjugate_cancel μ h f⟩)

theorem circleUnitary_coe (μ : Measure ℂ) (h : ∀ᵐ z ∂μ, ‖z‖ = 1)
    (f : CircleHilbert μ) :
    ⇑(circleUnitary μ h f) =ᵐ[μ] fun z => z * f z := by
  have he : circleUnitary μ h f = coordinateIsometry μ h f := rfl
  rw [he]
  exact coordinateIsometry_coe μ h f

private theorem circlePower_memLp {c : ℕ → ℂ} {b : ℝ}
    (P : CircleMomentWitness c b) (k : ℕ) :
    MemLp (fun z : ℂ => z ^ k) 2 P.measure := by
  letI : IsFiniteMeasure P.measure := P.finite
  have hc : Continuous (fun z : ℂ => z ^ k) := by fun_prop
  have hm : MemLp (fun _ : ℂ => (1 : ℂ)) 2 P.measure := memLp_const _
  apply hm.congr_norm hc.aestronglyMeasurable
  filter_upwards [P.onCircle] with z hz
  simp [norm_pow, hz]

def circlePower {c : ℕ → ℂ} {b : ℝ} (P : CircleMomentWitness c b) (k : ℕ) :
    CircleHilbert P.measure :=
  (circlePower_memLp P k).toLp (fun z => z ^ k)

theorem circlePower_coe {c : ℕ → ℂ} {b : ℝ} (P : CircleMomentWitness c b) (k : ℕ) :
    ⇑(circlePower P k) =ᵐ[P.measure] fun z => z ^ k :=
  MemLp.coeFn_toLp _

theorem circlePower_succ {c : ℕ → ℂ} {b : ℝ} (P : CircleMomentWitness c b) (k : ℕ) :
    circleUnitary P.measure P.onCircle (circlePower P k) = circlePower P (k + 1) := by
  apply Lp.ext
  filter_upwards [circleUnitary_coe P.measure P.onCircle (circlePower P k),
    circlePower_coe P k, circlePower_coe P (k + 1)] with z h1 h2 h3
  rw [h1, h2, h3, pow_succ']

def fullMoment {c : ℕ → ℂ} {b : ℝ} (P : CircleMomentWitness c b) (k : ℕ) : ℂ :=
  ∫ z : ℂ, z ^ k ∂P.measure

theorem inner_circlePower {c : ℕ → ℂ} {b : ℝ}
    (P : CircleMomentWitness c b) (k : ℕ) :
    inner ℂ (circlePower P 0) (circlePower P k) = fullMoment P k := by
  unfold fullMoment
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [circlePower_coe P 0, circlePower_coe P k] with z h0 hk
  rw [h0, hk, pow_zero]
  simp

/-- Actual unitary moment certificate, including its Hilbert space and orbit.
The source is the arithmetic density construction, not a stored RH assertion. -/
structure AAURWitness (c : ℕ → ℂ) (b : ℝ) where
  measure : Measure ℂ
  unitary : CircleHilbert measure ≃ₗᵢ[ℂ] CircleHilbert measure
  vector : CircleHilbert measure
  orbit : ℕ → CircleHilbert measure
  orbit_zero : orbit 0 = vector
  orbit_succ : ∀ k, orbit (k + 1) = unitary (orbit k)
  moment : ∀ k : ℕ, 0 < k →
    weightedCoefficient c b k = inner ℂ vector (orbit k)

def AAUR (c : ℕ → ℂ) : Prop :=
  ∀ b : ℝ, 1 < b → Nonempty (AAURWitness c b)

def aaurWitness_of_circleMoments {c : ℕ → ℂ} {b : ℝ}
    (P : CircleMomentWitness c b) : AAURWitness c b where
  measure := P.measure
  unitary := circleUnitary P.measure P.onCircle
  vector := circlePower P 0
  orbit := circlePower P
  orbit_zero := rfl
  orbit_succ := fun k => (circlePower_succ P k).symm
  moment := by
    intro k hk
    rw [inner_circlePower]
    exact P.moments k hk

theorem aaur_of_circleMoments (c : ℕ → ℂ) (h : CircleMoments c) : AAUR c := by
  intro b hb
  obtain ⟨P⟩ := h b hb
  exact ⟨aaurWitness_of_circleMoments P⟩

theorem positivePairs_of_aaur (c : ℕ → ℂ) (h : AAUR c) : PositivePairs c := by
  intro b hb
  obtain ⟨P⟩ := h b hb
  exact ⟨‖P.vector‖ ^ 2, sq_nonneg _,
    positivePairs_at_of_unitaryOrbit c b P.unitary P.vector P.orbit
      P.orbit_zero P.orbit_succ P.moment⟩

theorem aaur_iff_weightedL2 (c : ℕ → ℂ) : AAUR c ↔ WeightedL2 c :=
  ⟨fun h => (weightedL2_iff_subexponential c).mpr
      (subexponential_of_positivePairs c (positivePairs_of_aaur c h)),
    fun h => aaur_of_circleMoments c ((circleMoments_iff_weightedL2_native c).mpr h)⟩

/-! The actual bounded operator and its disk resolvent. -/
def circleOperator {c : ℕ → ℂ} {b : ℝ} (P : CircleMomentWitness c b) :
    CircleHilbert P.measure →L[ℂ] CircleHilbert P.measure :=
  (circleUnitary P.measure P.onCircle).toLinearIsometry.toContinuousLinearMap

theorem circleOperator_norm_le {c : ℕ → ℂ} {b : ℝ} (P : CircleMomentWitness c b) :
    ‖circleOperator P‖ ≤ 1 :=
  (circleUnitary P.measure P.onCircle).toLinearIsometry.norm_toContinuousLinearMap_le

theorem diskOperator_norm_lt {c : ℕ → ℂ} {b : ℝ} (P : CircleMomentWitness c b)
    (w : ℂ) (hw : ‖w‖ < 1) : ‖w • circleOperator P‖ < 1 := by
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left (circleOperator_norm_le P) (norm_nonneg w)).trans_lt
    (by simpa using hw)

def aaurResolvent {c : ℕ → ℂ} {b : ℝ} (P : CircleMomentWitness c b) (w : ℂ) :
    CircleHilbert P.measure →L[ℂ] CircleHilbert P.measure :=
  (1 - w • circleOperator P)⁻¹ʳ

theorem aaurResolvent_isUnit {c : ℕ → ℂ} {b : ℝ} (P : CircleMomentWitness c b)
    (w : ℂ) (hw : ‖w‖ < 1) :
    IsUnit (1 - w • circleOperator P) :=
  isUnit_one_sub_of_norm_lt_one (diskOperator_norm_lt P w hw)

theorem aaurResolvent_hasSum {c : ℕ → ℂ} {b : ℝ} (P : CircleMomentWitness c b)
    (w : ℂ) (hw : ‖w‖ < 1) :
    HasSum (fun k : ℕ => (w • circleOperator P) ^ k) (aaurResolvent P w) :=
  hasSum_geom_series_inverse _ (diskOperator_norm_lt P w hw)

theorem circleOperator_pow_apply {c : ℕ → ℂ} {b : ℝ}
    (P : CircleMomentWitness c b) (w : ℂ) (k : ℕ) :
    ((w • circleOperator P) ^ k) (circlePower P 0) =
      w ^ k • circlePower P k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      ((w • circleOperator P) ^ (k + 1)) (circlePower P 0) =
          (w • circleOperator P) (((w • circleOperator P) ^ k) (circlePower P 0)) := by
            rw [pow_succ']
            rfl
      _ = (w • circleOperator P) (w ^ k • circlePower P k) := by rw [ih]
      _ = w ^ (k + 1) • circlePower P (k + 1) := by
        change w • circleUnitary P.measure P.onCircle (w ^ k • circlePower P k) = _
        rw [map_smul, circlePower_succ, smul_smul, pow_succ']

/-- Scalar matrix element of the genuine inverse operator. The zeroth
moment is the measure mass; positive moments are the arithmetic sequence. -/
theorem aaurScalarResolvent_hasSum {c : ℕ → ℂ} {b : ℝ}
    (P : CircleMomentWitness c b) (w : ℂ) (hw : ‖w‖ < 1) :
    HasSum (fun k : ℕ => w ^ k * fullMoment P k)
      (inner ℂ (circlePower P 0) (aaurResolvent P w (circlePower P 0))) := by
  let F : (CircleHilbert P.measure →L[ℂ] CircleHilbert P.measure) →L[ℂ] ℂ :=
    (innerSL ℂ (circlePower P 0)).comp
      (ContinuousLinearMap.apply ℂ (CircleHilbert P.measure) (circlePower P 0))
  have hs := F.hasSum (aaurResolvent_hasSum P w hw)
  have he : (fun k : ℕ => F ((w • circleOperator P) ^ k)) =
      (fun k : ℕ => w ^ k * fullMoment P k) := by
    funext k
    change inner ℂ (circlePower P 0) (((w • circleOperator P) ^ k) (circlePower P 0)) = _
    rw [circleOperator_pow_apply, inner_smul_right, inner_circlePower]
  rw [he] at hs
  exact hs

theorem aaurScalarResolvent_arithmeticMoment {c : ℕ → ℂ} {b : ℝ}
    (P : CircleMomentWitness c b) (k : ℕ) (hk : 0 < k) :
    fullMoment P k = weightedCoefficient c b k :=
  (P.moments k hk).symm

def AutomorphicAAUR (A : AutomorphicData) : Prop :=
  ∀ D : A.Datum, AAUR (finitePrimeLaguerre A D)

theorem automorphicAAUR_iff_weightedL2 (A : AutomorphicData) :
    AutomorphicAAUR A ↔ AutomorphicWeightedL2 A := by
  constructor
  · intro h D
    exact (aaur_iff_weightedL2 _).mp (h D)
  · intro h D
    exact (aaur_iff_weightedL2 _).mpr (h D)

theorem GRAND_RH_COMPLETED_FROM_AAUR
    (A : AutomorphicData) (C : CompletedData A) (U : CompletedAutomorphicUniverse)
    (E : ExactCompletedCoverage C U) (tail : ExponentialTail A)
    (obs : TaylorObstruction A) (h : AutomorphicAAUR A) :
    GRAND_RH_COMPLETED_ON U :=
  GRAND_RH_COMPLETED_FROM_WEIGHTED_L2 A C U E tail obs
    ((automorphicAAUR_iff_weightedL2 A).mp h)

theorem completedRH_iff_automorphicAAUR
    (A : AutomorphicData) (C : CompletedData A)
    (tail : ExponentialTail A) (obs : TaylorObstruction A)
    (control : NoRightZeroTaylorControl A) (exactRight : CompletedRightExactness A C) :
    GRAND_RH_COMPLETED C ↔ AutomorphicAAUR A :=
  (completedRH_iff_automorphicWeightedL2 A C tail obs control exactRight).trans
    (automorphicAAUR_iff_weightedL2 A).symm

end GrandRHNativeAAUR
end LanglandsAssembly
