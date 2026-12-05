import LanglandsAssembly.GrandRHAxiomTransport

set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal Topology

namespace LanglandsAssembly
namespace GrandRHFourierClosure

open GrandRHArithmeticSkeleton GrandRHAxiomTransport

/-!
# Weighted arithmetic summability, full Toeplitz equivalence and AAUR density

All arithmetic statements below are for the actual finite prime–Laguerre
sequence when instantiated by finitePrimeLaguerre. No new custom axiom.
The scalar Fourier integral exchange and the concrete normalized Haar base
are kept explicit in the measure-level receiving theorem.
-/

def WeightedL1 (c : ℕ → ℂ) : Prop :=
  ∀ b : ℝ, 1 < b → Summable (fun k : ℕ => ‖weightedCoefficient c b k‖)

def weightMass (c : ℕ → ℂ) (b : ℝ) : ℝ :=
  ∑' k : ℕ, ‖weightedCoefficient c b k‖

theorem weightMass_nonneg (c : ℕ → ℂ) (b : ℝ) :
    0 ≤ weightMass c b :=
  tsum_nonneg (fun _ => norm_nonneg _)

/-- Subexponential growth yields absolute summability at every disk radius. -/
theorem weightedL1_of_subexponential (c : ℕ → ℂ)
    (h : Subexponential c) : WeightedL1 c := by
  intro b hb
  let q : ℝ := (1 + b) / 2
  have hb0 : 0 < b := by linarith
  have hq1 : 1 < q := by dsimp [q]; linarith
  have hqb : q < b := by dsimp [q]; linarith
  have hq0 : 0 < q := by linarith
  obtain ⟨C, hC, hbound⟩ := h q hq1
  have hr0 : 0 ≤ q / b := div_nonneg hq0.le hb0.le
  have hr1 : q / b < 1 := (div_lt_iff₀ hb0).2 (by simpa using hqb)
  have hg : Summable (fun k : ℕ => C * (q / b) ^ k) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left C
  apply Summable.of_nonneg_of_le (fun k => norm_nonneg (weightedCoefficient c b k)) ?_ hg
  intro k
  rw [norm_weightedCoefficient c b hb0 k, div_pow]
  calc
    ‖c k‖ / b ^ k ≤ (C * q ^ k) / b ^ k :=
      div_le_div_of_nonneg_right (hbound k) (pow_nonneg hb0.le k)
    _ = C * (q ^ k / b ^ k) := mul_div_assoc _ _ _

theorem subexponential_of_weightedL1 (c : ℕ → ℂ)
    (h : WeightedL1 c) : Subexponential c := by
  intro b hb
  have hb0 : 0 < b := by linarith
  refine ⟨weightMass c b, weightMass_nonneg c b, ?_⟩
  intro k
  have hs : ‖weightedCoefficient c b k‖ ≤ weightMass c b := by
    have hh := Summable.sum_le_tsum ({k} : Finset ℕ)
      (fun j _ => norm_nonneg (weightedCoefficient c b j)) (h b hb)
    simpa [weightMass] using hh
  rw [norm_weightedCoefficient c b hb0 k] at hs
  exact (div_le_iff₀ (pow_pos hb0 k)).mp hs

theorem weightedL1_iff_subexponential (c : ℕ → ℂ) :
    WeightedL1 c ↔ Subexponential c :=
  ⟨subexponential_of_weightedL1 c, weightedL1_of_subexponential c⟩

/-- Upper-triangle nonnegative gap weights. -/
def gapWeight (w : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if i < j then w (j - i) else 0

/-- Each upper-triangle row is bounded by the same absolutely summable mass. -/
theorem gapRow_le (w : ℕ → ℝ) (hn : ∀ k, 0 ≤ w k) (hw : Summable w)
    (S : Finset ℕ) (i : ℕ) :
    (∑ j ∈ S, gapWeight w i j) ≤ ∑' k, w k := by
  classical
  let T : Finset ℕ := S.filter (fun j => i < j)
  have hi : Set.InjOn (fun j : ℕ => j - i) (T : Set ℕ) := by
    intro a ha b hb hab
    have ha' := (Finset.mem_filter.mp (show a ∈ T from ha)).2
    have hb' := (Finset.mem_filter.mp (show b ∈ T from hb)).2
    change a - i = b - i at hab
    omega
  calc
    (∑ j ∈ S, gapWeight w i j) = ∑ j ∈ T, w (j - i) := by
      simp only [T, gapWeight, Finset.sum_filter]
    _ = ∑ k ∈ T.image (fun j => j - i), w k := (Finset.sum_image hi).symm
    _ ≤ ∑' k, w k := Summable.sum_le_tsum _ (fun k _ => hn k) hw

/-- Each upper-triangle column has the same bound, independently of support size. -/
theorem gapColumn_le (w : ℕ → ℝ) (hn : ∀ k, 0 ≤ w k) (hw : Summable w)
    (S : Finset ℕ) (j : ℕ) :
    (∑ i ∈ S, gapWeight w i j) ≤ ∑' k, w k := by
  classical
  let T : Finset ℕ := S.filter (fun i => i < j)
  have hi : Set.InjOn (fun i : ℕ => j - i) (T : Set ℕ) := by
    intro a ha b hb hab
    have ha' := (Finset.mem_filter.mp (show a ∈ T from ha)).2
    have hb' := (Finset.mem_filter.mp (show b ∈ T from hb)).2
    change j - a = j - b at hab
    omega
  calc
    (∑ i ∈ S, gapWeight w i j) = ∑ i ∈ T, w (j - i) := by
      simp only [T, gapWeight, Finset.sum_filter]
    _ = ∑ k ∈ T.image (fun i => j - i), w k := (Finset.sum_image hi).symm
    _ ≤ ∑' k, w k := Summable.sum_le_tsum _ (fun k _ => hn k) hw

private theorem abs_cross_le (a x y : ℂ) :
    |2 * (star x * a * y).re| ≤ ‖a‖ * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have hn : ‖star x * a * y‖ = ‖x‖ * ‖a‖ * ‖y‖ := by simp [norm_mul]
  have hr := Complex.abs_re_le_norm (star x * a * y)
  rw [hn] at hr
  have hs : 0 ≤ ‖a‖ * (‖x‖ - ‖y‖) ^ 2 :=
    mul_nonneg (norm_nonneg _) (sq_nonneg _)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith only [hr, hs]

/-- Sharp form bound with the full mass (including k=0 harmlessly). -/
theorem abs_offDiagonal_le_mass (c : ℕ → ℂ) (b : ℝ)
    (hw : Summable (fun k : ℕ => ‖weightedCoefficient c b k‖))
    (S : Finset ℕ) (x : ℕ → ℂ) :
    |offDiagonalForm c b S x| ≤ (2 * weightMass c b) * vectorEnergy S x := by
  classical
  let w : ℕ → ℝ := fun k => ‖weightedCoefficient c b k‖
  let f : ℕ → ℕ → ℝ := fun i j =>
    if i < j then 2 * (star (x i) * weightedCoefficient c b (j - i) * x j).re
    else 0
  let g : ℕ → ℕ → ℝ := fun i j =>
    gapWeight w i j * (‖x i‖ ^ 2 + ‖x j‖ ^ 2)
  have hn : ∀ k, 0 ≤ w k := fun k => norm_nonneg _
  have hs : Summable w := hw
  have hterm : ∀ i j, |f i j| ≤ g i j := by
    intro i j
    by_cases hij : i < j
    · simpa only [f, g, gapWeight, if_pos hij, w] using
        abs_cross_le (weightedCoefficient c b (j - i)) (x i) (x j)
    · simp [f, g, gapWeight, hij]
  have hsumUpper : (∑ i ∈ S, ∑ j ∈ S, f i j) ≤ ∑ i ∈ S, ∑ j ∈ S, g i j :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
      (le_abs_self (f i j)).trans (hterm i j)))
  have hsumLower :
      (∑ i ∈ S, ∑ j ∈ S, -g i j) ≤ ∑ i ∈ S, ∑ j ∈ S, f i j :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
      (neg_le_neg (hterm i j)).trans (neg_abs_le (f i j))))
  have habs : |offDiagonalForm c b S x| ≤ ∑ i ∈ S, ∑ j ∈ S, g i j := by
    apply abs_le.mpr
    constructor
    · simpa only [Finset.sum_neg_distrib, offDiagonalForm, f] using hsumLower
    · exact hsumUpper
  have hrow : (∑ i ∈ S, ∑ j ∈ S, gapWeight w i j * ‖x i‖ ^ 2) ≤
      weightMass c b * vectorEnergy S x := calc
    _ = ∑ i ∈ S, (∑ j ∈ S, gapWeight w i j) * ‖x i‖ ^ 2 := by
      simp only [Finset.sum_mul]
    _ ≤ ∑ i ∈ S, weightMass c b * ‖x i‖ ^ 2 :=
      Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_right (gapRow_le w hn hs S i) (sq_nonneg _))
    _ = _ := by simp only [vectorEnergy, Finset.mul_sum]
  have hcol : (∑ i ∈ S, ∑ j ∈ S, gapWeight w i j * ‖x j‖ ^ 2) ≤
      weightMass c b * vectorEnergy S x := calc
    _ = ∑ j ∈ S, ∑ i ∈ S, gapWeight w i j * ‖x j‖ ^ 2 := Finset.sum_comm
    _ = ∑ j ∈ S, (∑ i ∈ S, gapWeight w i j) * ‖x j‖ ^ 2 := by
      simp only [Finset.sum_mul]
    _ ≤ ∑ j ∈ S, weightMass c b * ‖x j‖ ^ 2 :=
      Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_right (gapColumn_le w hn hs S j) (sq_nonneg _))
    _ = _ := by simp only [vectorEnergy, Finset.mul_sum]
  have hdecomp : (∑ i ∈ S, ∑ j ∈ S, g i j) =
      (∑ i ∈ S, ∑ j ∈ S, gapWeight w i j * ‖x i‖ ^ 2) +
      (∑ i ∈ S, ∑ j ∈ S, gapWeight w i j * ‖x j‖ ^ 2) := by
    simp only [g, mul_add, Finset.sum_add_distrib]
  calc
    |offDiagonalForm c b S x| ≤ ∑ i ∈ S, ∑ j ∈ S, g i j := habs
    _ ≤ weightMass c b * vectorEnergy S x + weightMass c b * vectorEnergy S x := by
      rw [hdecomp]
      exact add_le_add hrow hcol
    _ = (2 * weightMass c b) * vectorEnergy S x := by ring

/-- No dimension-dependent constant and no Herglotz theorem is needed. -/
theorem positiveToeplitz_of_weightedL1 (c : ℕ → ℂ)
    (h : WeightedL1 c) : PositiveToeplitz c := by
  intro b hb
  refine ⟨2 * weightMass c b, mul_nonneg (by norm_num) (weightMass_nonneg c b), ?_⟩
  intro S x
  have ha := (abs_le.mp (abs_offDiagonal_le_mass c b (h b hb) S x)).1
  linarith

theorem positiveToeplitz_iff_weightedL1 (c : ℕ → ℂ) :
    PositiveToeplitz c ↔ WeightedL1 c :=
  ⟨fun h => weightedL1_of_subexponential c
      (subexponential_of_positivePairs c (positivePairs_of_positiveToeplitz c h)),
    positiveToeplitz_of_weightedL1 c⟩

/-- Historical variation V(N)=1 makes HVR transfer exactly Toeplitz positivity. -/
theorem hvrTransfer_iff_positiveToeplitz (V : HVRBernsteinGrowth) (c : ℕ → ℂ) :
    HVRTransfer V c ↔ PositiveToeplitz c := by
  constructor
  · exact positiveToeplitz_of_hvrTransfer V c
  · intro h b hb
    obtain ⟨M, hM, hp⟩ := h b hb
    refine ⟨M, hM, ?_⟩
    intro S x
    rw [V.variation_one, mul_one]
    have hh := hp S x
    linarith

theorem hvrTransfer_iff_weightedL1 (V : HVRBernsteinGrowth) (c : ℕ → ℂ) :
    HVRTransfer V c ↔ WeightedL1 c :=
  (hvrTransfer_iff_positiveToeplitz V c).trans (positiveToeplitz_iff_weightedL1 c)

/-! Explicit arithmetic density. The Fourier base is normalized Haar measure
in the intended application; its orthogonality and integration interface
remain external but do not assert any RH or arithmetic growth proposition. -/

def circleTerm (c : ℕ → ℂ) (b : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  if k = 0 then 0 else weightedCoefficient c b k * (star z) ^ k

def circleSeries (c : ℕ → ℂ) (b : ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, circleTerm c b k z

def circleDensity (c : ℕ → ℂ) (b : ℝ) (z : ℂ) : ℝ :=
  1 + 2 * weightMass c b + 2 * (circleSeries c b z).re

theorem circleTerm_norm_le (c : ℕ → ℂ) (b : ℝ) (k : ℕ) (z : ℂ)
    (hz : ‖z‖ = 1) :
    ‖circleTerm c b k z‖ ≤ ‖weightedCoefficient c b k‖ := by
  by_cases hk : k = 0
  · simp [circleTerm, hk]
  · simp [circleTerm, hk, norm_mul, norm_pow, hz]

theorem circleSeries_summable (c : ℕ → ℂ) (b : ℝ) (z : ℂ)
    (hz : ‖z‖ = 1)
    (hw : Summable (fun k : ℕ => ‖weightedCoefficient c b k‖)) :
    Summable (fun k => circleTerm c b k z) :=
  hw.of_norm_bounded (fun k => circleTerm_norm_le c b k z hz)

theorem circleDensity_bounds (c : ℕ → ℂ) (b : ℝ) (z : ℂ)
    (hz : ‖z‖ = 1)
    (hw : Summable (fun k : ℕ => ‖weightedCoefficient c b k‖)) :
    1 ≤ circleDensity c b z ∧ circleDensity c b z ≤ 1 + 4 * weightMass c b := by
  have hn : ‖circleSeries c b z‖ ≤ weightMass c b :=
    tsum_of_norm_bounded hw.hasSum (fun k => circleTerm_norm_le c b k z hz)
  have ha := abs_le.mp ((Complex.abs_re_le_norm (circleSeries c b z)).trans hn)
  constructor <;> unfold circleDensity <;> linarith [ha.1, ha.2]

structure CircleFourierBase where
  measure : Measure ℂ
  probability : IsProbabilityMeasure measure
  onCircle : ∀ᵐ z ∂measure, ‖z‖ = 1
  powerIntegrable : ∀ k : ℕ, Integrable (fun z : ℂ => z ^ k) measure
  mixedIntegrable : ∀ j k : ℕ,
    Integrable (fun z : ℂ => (star z) ^ j * z ^ k) measure
  positivePowerZero : ∀ k : ℕ, 0 < k → (∫ z : ℂ, z ^ k ∂measure) = 0
  mixedOrthogonal : ∀ j k : ℕ,
    (∫ z : ℂ, (star z) ^ j * z ^ k ∂measure) = if j = k then 1 else 0

def harmonicTerm (c : ℕ → ℂ) (b : ℝ) (j k : ℕ) (z : ℂ) : ℂ :=
  if j = 0 then 0 else
    weightedCoefficient c b j * ((star z) ^ j * z ^ k) +
      star (weightedCoefficient c b j) * z ^ (j + k)

/-- Fourier-series exchange for the explicit density. No moment existence is
assumed: the resulting measure is defined below by withDensity. -/
structure DensityFourierExchange (c : ℕ → ℂ) (b : ℝ) (B : CircleFourierBase) : Prop where
  measurableDensity : Measurable (fun z : ℂ => ENNReal.ofReal (circleDensity c b z))
  expansion : ∀ k : ℕ, 0 < k →
    (∫ z : ℂ, circleDensity c b z • z ^ k ∂B.measure) =
      ((1 + 2 * weightMass c b : ℝ) : ℂ) * (∫ z : ℂ, z ^ k ∂B.measure) +
        ∑' j : ℕ, ∫ z : ℂ, harmonicTerm c b j k z ∂B.measure

theorem harmonicIntegral (c : ℕ → ℂ) (b : ℝ) (B : CircleFourierBase)
    (j k : ℕ) (hk : 0 < k) :
    (∫ z : ℂ, harmonicTerm c b j k z ∂B.measure) =
      if j = k then weightedCoefficient c b k else 0 := by
  by_cases hj : j = 0
  · subst j
    simp [harmonicTerm, Nat.ne_of_gt hk, Ne.symm (Nat.ne_of_gt hk)]
  · have h1 := (B.mixedIntegrable j k).const_mul (weightedCoefficient c b j)
    have h2 := (B.powerIntegrable (j + k)).const_mul (star (weightedCoefficient c b j))
    have hjk : 0 < j + k := by omega
    simp only [harmonicTerm, if_neg hj]
    rw [integral_add h1 h2, integral_const_mul, integral_const_mul,
      B.mixedOrthogonal, B.positivePowerZero (j + k) hjk]
    by_cases he : j = k
    · subst j; simp
    · simp [he]

theorem densityFourierMoment (c : ℕ → ℂ) (b : ℝ) (B : CircleFourierBase)
    (E : DensityFourierExchange c b B) (k : ℕ) (hk : 0 < k) :
    (∫ z : ℂ, circleDensity c b z • z ^ k ∂B.measure) =
      weightedCoefficient c b k := by
  rw [E.expansion k hk, B.positivePowerZero k hk, mul_zero, zero_add]
  simp_rw [harmonicIntegral c b B _ k hk]
  simp

/-- Explicit positive measure, not a Herglotz existence axiom. -/
def densityMeasure (c : ℕ → ℂ) (b : ℝ) (B : CircleFourierBase) : Measure ℂ :=
  B.measure.withDensity (fun z => ENNReal.ofReal (circleDensity c b z))

theorem densityMeasure_finite (c : ℕ → ℂ) (b : ℝ) (B : CircleFourierBase)
    (hw : Summable (fun k : ℕ => ‖weightedCoefficient c b k‖)) :
    IsFiniteMeasure (densityMeasure c b B) := by
  letI : IsProbabilityMeasure B.measure := B.probability
  apply isFiniteMeasure_withDensity
  apply ne_of_lt
  calc
    (∫⁻ z : ℂ, ENNReal.ofReal (circleDensity c b z) ∂B.measure) ≤
        ∫⁻ _ : ℂ, ENNReal.ofReal (1 + 4 * weightMass c b) ∂B.measure := by
      apply lintegral_mono_ae
      filter_upwards [B.onCircle] with z hz
      exact ENNReal.ofReal_le_ofReal (circleDensity_bounds c b z hz hw).2
    _ = ENNReal.ofReal (1 + 4 * weightMass c b) := by simp
    _ < ∞ := ENNReal.ofReal_lt_top

/-- Native measure construction from the explicit Fourier density, conditional
only on the standard Fourier base and series-exchange interfaces. -/
def circleMomentWitness_of_density (c : ℕ → ℂ) (b : ℝ) (B : CircleFourierBase)
    (E : DensityFourierExchange c b B)
    (hw : Summable (fun k : ℕ => ‖weightedCoefficient c b k‖)) :
    CircleMomentWitness c b where
  measure := densityMeasure c b B
  finite := densityMeasure_finite c b B hw
  onCircle := by
    unfold densityMeasure
    apply (ae_withDensity_iff E.measurableDensity).2
    filter_upwards [B.onCircle] with z hz
    exact fun _ => hz
  moments := by
    intro k hk
    symm
    unfold densityMeasure
    rw [integral_withDensity_eq_integral_toReal_smul E.measurableDensity
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    calc
      _ = ∫ z : ℂ, circleDensity c b z • z ^ k ∂B.measure := by
        apply integral_congr_ae
        filter_upwards [B.onCircle] with z hz
        have hn : 0 ≤ circleDensity c b z := by
          linarith [(circleDensity_bounds c b z hz hw).1]
        rw [ENNReal.toReal_ofReal hn]
      _ = weightedCoefficient c b k := densityFourierMoment c b B E k hk

theorem circleMoments_of_weightedL1 (c : ℕ → ℂ) (B : CircleFourierBase)
    (E : ∀ b : ℝ, 1 < b → DensityFourierExchange c b B)
    (h : WeightedL1 c) : CircleMoments c :=
  fun b hb => ⟨circleMomentWitness_of_density c b B (E b hb) (h b hb)⟩

theorem circleMoments_iff_weightedL1 (c : ℕ → ℂ) (B : CircleFourierBase)
    (E : ∀ b : ℝ, 1 < b → DensityFourierExchange c b B) :
    CircleMoments c ↔ WeightedL1 c :=
  ⟨fun h => weightedL1_of_subexponential c
      (subexponential_of_positivePairs c (positivePairs_of_circleMoments c h)),
    circleMoments_of_weightedL1 c B E⟩

/-! Universal automorphic arithmetic atlas. -/
def AutomorphicWeightedL1 (A : AutomorphicData) : Prop :=
  ∀ D : A.Datum, WeightedL1 (finitePrimeLaguerre A D)

theorem automorphicHVR_iff_weightedL1 (A : AutomorphicData) (V : HVRBernsteinGrowth) :
    AutomorphicHVRTransfer A V ↔ AutomorphicWeightedL1 A := by
  constructor
  · intro h D
    exact (hvrTransfer_iff_weightedL1 V (finitePrimeLaguerre A D)).mp (h D)
  · intro h D
    exact (hvrTransfer_iff_weightedL1 V (finitePrimeLaguerre A D)).mpr (h D)

theorem finiteArithmeticBound_iff_weightedL1 (A : AutomorphicData) :
    FiniteArithmeticBound A ↔ AutomorphicWeightedL1 A := by
  constructor
  · intro h D
    exact weightedL1_of_subexponential _ (h D)
  · intro h D
    exact subexponential_of_weightedL1 _ (h D)

/-- Right-half readout in the reverse direction, required only for the
completed-RH equivalence. This excludes spurious trivial-zero readouts. -/
def CompletedRightExactness (A : AutomorphicData) (C : CompletedData A) : Prop :=
  ∀ (D : A.Datum) (ρ : ℂ), NontrivialZero A D ρ → (1 : ℝ) / 2 < ρ.re →
    C.completion D ρ = 0

theorem completedRH_iff_automorphicWeightedL1 (A : AutomorphicData) (C : CompletedData A)
    (tail : ExponentialTail A) (obs : TaylorObstruction A)
    (control : NoRightZeroTaylorControl A) (exactRight : CompletedRightExactness A C) :
    GRAND_RH_COMPLETED C ↔ AutomorphicWeightedL1 A := by
  constructor
  · intro h D
    have hr : RightZeroFreeAt A D := by
      intro ρ hz hpos
      have hh := h D ρ (exactRight D ρ hz hpos)
      linarith
    have ht := control D hr
    exact weightedL1_of_subexponential _
      ((subexponential_iff_of_boundedDifference
        (boundedDifference_of_exponentialTail A tail D)).mp ht)
  · intro h
    exact completedRH_of_rightZeroFree A C
      (rightZeroFree_of_finiteArithmeticBound A tail obs
        ((finiteArithmeticBound_iff_weightedL1 A).mpr h))

/-- The selected HVR capstone may now be supplied by weighted arithmetic L1. -/
theorem GRAND_RH_COMPLETED_FROM_WEIGHTED_L1 (A : AutomorphicData) (C : CompletedData A)
    (U : CompletedAutomorphicUniverse) (E : ExactCompletedCoverage C U)
    (tail : ExponentialTail A) (obs : TaylorObstruction A)
    (h : AutomorphicWeightedL1 A) : GRAND_RH_COMPLETED_ON U :=
  completedRH_on_of_coverage C U E
    (completedRH_of_rightZeroFree A C
      (rightZeroFree_of_finiteArithmeticBound A tail obs
        ((finiteArithmeticBound_iff_weightedL1 A).mpr h)))

end GrandRHFourierClosure
end LanglandsAssembly
