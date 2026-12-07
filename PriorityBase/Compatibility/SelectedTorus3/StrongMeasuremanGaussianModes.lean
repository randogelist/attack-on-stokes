import StrongMeasuremanGaussianCoefficients
import MeasuremanPeriodicData
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct
import GaussianCoordinates

/-! The two real transverse polarizations and their trigonometric waves on
the period-one physical three-torus. -/

namespace StrongMeasureman.TorusModes
open ModifiedNSE Matrix MeasureTheory
open scoped Matrix RealInnerProductSpace ContDiff

noncomputable section

abbrev Frequency := Fin 3 → ℤ
abbrev Vector := EuclideanSpace ℝ (Fin 3)

def direction (k : Frequency) : Vector := WithLp.toLp 2 (fun i => (k i : ℝ))

private def unit (v : Vector) : Vector := ‖v‖⁻¹ • v

private theorem norm_unit {v : Vector} (h : v ≠ 0) : ‖unit v‖ = 1 := by
  simp [unit, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), norm_ne_zero_iff.mpr h]

private theorem direction_ne_zero {k : Frequency} (hk : k ≠ 0) : direction k ≠ 0 := by
  intro h
  apply hk
  funext i
  have eqn := congrArg (fun x : Vector => x i) h
  change (k i : ℝ) = 0 at eqn
  change k i = 0
  exact_mod_cast eqn

/-- A positive multiple of the projection of the first coordinate vector that
is not parallel to k. On the first coordinate axis this vector is e₂. -/
def projectedAxis (k : Frequency) : Vector :=
  let a := (k 0 : ℝ)
  let b := (k 1 : ℝ)
  let c := (k 2 : ℝ)
  WithLp.toLp 2 (if k 1 = 0 ∧ k 2 = 0 then ![0, 1, 0]
    else ![b ^ 2 + c ^ 2, -a*b, -a*c])

private theorem axis_ne_zero (k : Frequency) : projectedAxis k ≠ 0 := by
  intro h
  by_cases hk : k 1 = 0 ∧ k 2 = 0
  · have eqn := congrArg (fun v : Vector => v 1) h
    simp [projectedAxis, hk] at eqn
  · have eqn := congrArg (fun v : Vector => v 0) h
    have hz : (k 1 : ℝ)^2 + (k 2 : ℝ)^2 = 0 := by simpa [projectedAxis, hk] using eqn
    apply hk
    constructor
    · exact_mod_cast (show (k 1 : ℝ) = 0 by nlinarith [sq_nonneg (k 2 : ℝ)])
    · exact_mod_cast (show (k 2 : ℝ) = 0 by nlinarith [sq_nonneg (k 1 : ℝ)])

private theorem direction_perp_axis (k : Frequency) : ⟪direction k, projectedAxis k⟫ = 0 := by
  by_cases hk : k 1 = 0 ∧ k 2 = 0
  · simp [direction, projectedAxis, hk, EuclideanSpace.inner_toLp_toLp,
      star_trivial, dotProduct, Fin.sum_univ_succ]
  · simp [direction, projectedAxis, hk, EuclideanSpace.inner_toLp_toLp,
      star_trivial, dotProduct, Fin.sum_univ_succ]
    ring

private def cross (v w : Vector) : Vector := WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp w)

def first (k : Frequency) : Vector := unit (projectedAxis k)
def second (k : Frequency) : Vector := cross (unit (direction k)) (first k)
def polarization (k : Frequency) (p : Fin 2) : Vector := ![first k, second k] p

private theorem perp_first (k : Frequency) : ⟪direction k, first k⟫ = 0 := by
  rw [first, unit, inner_smul_right, direction_perp_axis, mul_zero]

private theorem cross_perp_left (v w : Vector) : ⟪v, cross v w⟫ = 0 := by
  simp [cross, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private theorem cross_perp_right (v w : Vector) : ⟪w, cross v w⟫ = 0 := by
  simp [cross, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

theorem direction_perp (k : Frequency) (p : Fin 2) : ⟪direction k, polarization k p⟫ = 0 := by
  refine GaussianCoordinates.polarization_cases (P := fun i => ⟪direction k, polarization k i⟫ = 0) ?_ ?_ p
  · exact perp_first k
  · by_cases hk : k = 0
    · subst k
      have hz : direction 0 = 0 := by ext i; simp [direction]
      rw [hz, inner_zero_left]
    · have h := cross_perp_left (unit (direction k)) (first k)
      change ⟪direction k, second k⟫ = 0
      change ⟪unit (direction k), second k⟫ = 0 at h
      rw [unit, real_inner_smul_left, mul_eq_zero] at h
      exact h.resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr (direction_ne_zero hk)))

theorem orthonormal_polarization (k : Frequency) (hk : k ≠ 0) :
    Orthonormal ℝ (polarization k) := by
  have h₁ : ‖first k‖ = 1 := norm_unit (axis_ne_zero k)
  have ho : ⟪unit (direction k), first k⟫ = 0 := by
    rw [unit, real_inner_smul_left, perp_first, mul_zero]
  have h₂ : ‖second k‖ = 1 := by
    rw [second, cross, InnerProductGeometry.norm_ofLp_crossProduct,
      (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mp ho,
      Real.sin_pi_div_two, norm_unit (direction_ne_zero hk), h₁]
    norm_num
  have hp := cross_perp_right (unit (direction k)) (first k)
  change ⟪first k, second k⟫ = 0 at hp
  rw [orthonormal_iff_ite]
  intro i j
  induction i using GaussianCoordinates.polarization_cases <;>
    induction j using GaussianCoordinates.polarization_cases <;> simp [polarization,
    h₁, h₂, hp, real_inner_comm (first k) (second k)]

/-- False selects cosine (the real part), true selects sine (the imaginary
part) of the period-one Fourier character. -/
def trig (k : Frequency) (sine : Bool) (x : Periodic.Torus 3) : ℝ :=
  if sine then (UnitAddTorus.mFourier k x).im else (UnitAddTorus.mFourier k x).re

def wave (k : Frequency) (p : Fin 2) (sine : Bool) : Physical.Field 3 :=
  fun x => (Real.sqrt 2 * trig k sine x) • polarization k p

private def mono (k : Frequency) (p : Fin 2) (sine : Bool) : Coeff 3 :=
  fun l i => if l = k then
    (if sine then -Complex.I else 1) * ((Real.sqrt 2 * polarization k p i : ℝ) : ℂ)
  else 0

private theorem mono_moments (k : Frequency) (p : Fin 2) (sine : Bool)
    (i : Fin 3) (m : ℕ) :
    Summable (fun l => LatticeMoments.wienerWeight m l * ‖mono k p sine l i‖) := by
  apply summable_of_ne_finset_zero (s := {k})
  intro l hl
  simp [mono, (by simpa using hl : l ≠ k)]

private theorem mono_transverse (k : Frequency) (p : Fin 2) (sine : Bool) (l : Frequency) :
    ∑ i, (l i : ℂ) * mono k p sine l i = 0 := by
  by_cases hl : l = k
  · subst l
    have h := direction_perp k p
    have hreal : (∑ i, (k i : ℝ) * polarization k p i) = 0 := by
      simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, direction,
        WithLp.ofLp_toLp, mul_comm] using h
    have hcx : (∑ i, (k i : ℂ) * ((polarization k p i : ℝ) : ℂ)) = 0 := by
      exact_mod_cast hreal
    simp only [mono, if_true, Complex.ofReal_mul]
    calc
      _ = ((if sine then -Complex.I else 1) * (Real.sqrt 2 : ℝ)) *
          (∑ i, (k i : ℂ) * ((polarization k p i : ℝ) : ℂ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [hcx, mul_zero]
  · simp [mono, hl]

private theorem field_mono (k : Frequency) (p : Fin 2) (sine : Bool) :
    PhysicalFourierSynthesis.field (mono k p sine) = wave k p sine := by
  funext x
  ext i
  change (∑' l, UnitAddTorus.mFourier l x * mono k p sine l i).re = _
  rw [tsum_eq_single k (fun l hl => by simp [mono, hl])]
  cases sine <;> simp [mono, wave, trig, PiLp.smul_apply, Complex.mul_re, Complex.mul_im] <;> ring

/-- Only the constant Fourier character has nonzero spatial mean. -/
theorem integral_character (k : Frequency) :
    (∫ x, UnitAddTorus.mFourier k x) = if k = 0 then 1 else 0 := by
  have hc : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simpa only [ENNReal.ofReal_one, one_smul] using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
  have hv : (volume : Measure (Periodic.Torus 3)) = Measure.pi
      (fun _ : Fin 3 => (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
    change Measure.pi (fun _ : Fin 3 => (volume : Measure UnitAddCircle)) = _
    rw [hc]
  rw [hv]
  by_cases hk : k = 0
  · subst k
    simp [UnitAddTorus.mFourier_zero]
  · rw [if_neg hk, UnitAddTorus.mFourier, ContinuousMap.coe_mk,
      integral_fintype_prod_eq_prod
        (μ := fun _ : Fin 3 => (AddCircle.haarAddCircle : Measure UnitAddCircle))
        (fun i (x : UnitAddCircle) => fourier (k i) x)]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
    have hki : k i ≠ 0 := hi
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
      (f := fun x : UnitAddCircle => fourier (k i) x)
      (fourier_add_half_inv_index hki (zero_lt_one : (0 : ℝ) < 1))

/-- Each real polarized sine or cosine is a smooth, mean-zero, solenoidal
physical datum for the periodic NSE. -/
theorem wave_admissible (k : Frequency) (hk : k ≠ 0) (p : Fin 2) (sine : Bool) :
    Periodic.Admissible (wave k p sine) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← field_mono]
    exact PhysicalFourierSynthesis.field_contDiff _ (mono_moments k p sine)
  · rw [← field_mono]
    exact PhysicalFourierSynthesis.divergence_field _ (mono_moments k p sine)
      (mono_transverse k p sine)
  · have hi : Integrable (UnitAddTorus.mFourier k : Periodic.Torus 3 → ℂ) :=
      (UnitAddTorus.mFourier k).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hmean : ∫ x, trig k sine x = 0 := by
      have h := integral_character k
      rw [if_neg hk] at h
      cases sine
      · exact (integral_re hi).trans (congrArg Complex.re h)
      · exact (integral_im hi).trans (congrArg Complex.im h)
    unfold wave
    rw [integral_smul_const, integral_const_mul, hmean, mul_zero, zero_smul]

/-- The polarizations span the full transverse plane at each nonzero
frequency. The order and orientations are the explicit ones above. -/
def polarizationBasis (k : Frequency) (hk : k ≠ 0) :
    OrthonormalBasis (Fin 2) ℝ (ℝ ∙ direction k)ᗮ := by
  let v : Fin 2 → (ℝ ∙ direction k)ᗮ := fun i =>
    ⟨polarization k i, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (direction_perp k i)⟩
  have hon : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    exact orthonormal_iff_ite.mp (orthonormal_polarization k hk)
  haveI : Fact (Module.finrank ℝ Vector = 2 + 1) := ⟨by simp⟩
  have hdim : Fintype.card (Fin 2) = Module.finrank ℝ (ℝ ∙ direction k)ᗮ := by
    rw [Submodule.finrank_orthogonal_span_singleton (n := 2) (direction_ne_zero hk)]
    decide
  exact OrthonormalBasis.mk hon (hon.linearIndependent.span_eq_top_of_card_eq_finrank hdim).ge

@[simp] theorem polarizationBasis_apply (k : Frequency) (hk : k ≠ 0) (p : Fin 2) :
    (polarizationBasis k hk p : Vector) = polarization k p := by
  simp [polarizationBasis]

private def phaseFactor (s : Bool) : ℂ := if s then -Complex.I else 1

private theorem integral_real_character (c : ℂ) (k : Frequency) :
    (∫ x, (c * UnitAddTorus.mFourier k x).re) = if k = 0 then c.re else 0 := by
  have hc : Continuous (fun x => c * UnitAddTorus.mFourier k x) :=
    continuous_const.mul (UnitAddTorus.mFourier k).continuous
  have hi := hc.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _)
  rw [show (∫ x, (c * UnitAddTorus.mFourier k x).re) = (∫ x, c * UnitAddTorus.mFourier k x).re
    from integral_re hi, integral_const_mul, integral_character]
  split <;> simp_all

private theorem trig_inner (k l : Frequency) (hn : k+l ≠ 0) (s t : Bool) :
    (∫ x, trig k s x * trig l t x) = if k = l ∧ s = t then 1/2 else 0 := by
  let A (x : Periodic.Torus 3) := ((phaseFactor s * phaseFactor t) * UnitAddTorus.mFourier (k+l) x).re
  let B (x : Periodic.Torus 3) := ((phaseFactor s * star (phaseFactor t)) * UnitAddTorus.mFourier (k + -l) x).re
  have eqn : (fun x => trig k s x * trig l t x) = fun x => (1/2 : ℝ) * (A x + B x) := by
    funext x
    cases s <;> cases t <;>
      simp [trig, A, B, phaseFactor, UnitAddTorus.mFourier_add, UnitAddTorus.mFourier_neg,
        Complex.mul_re, Complex.mul_im] <;> ring
  have hA : Continuous A := Complex.continuous_re.comp (continuous_const.mul (UnitAddTorus.mFourier _).continuous)
  have hB : Continuous B := Complex.continuous_re.comp (continuous_const.mul (UnitAddTorus.mFourier _).continuous)
  rw [eqn, integral_const_mul, integral_add (hA.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (hB.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  simp only [A, B, integral_real_character, if_neg hn, zero_add]
  by_cases he : k = l
  · subst l
    cases s <;> cases t <;> simp [phaseFactor]
  · have hh : k + -l ≠ 0 := by simpa [← sub_eq_add_neg, sub_eq_zero] using he
    simp [hh, he]

/-- On a half-lattice, the two `√2`-normalized real trigonometric waves
for each polarization have the Kronecker-delta L² inner product. -/
theorem integral_inner_wave (k l : Frequency) (hk : k ≠ 0) (hn : k+l ≠ 0)
    (p q : Fin 2) (s t : Bool) :
    (∫ x, ⟪wave k p s x, wave l q t x⟫) = if k = l ∧ p = q ∧ s = t then 1 else 0 := by
  calc
    _ = (2 * ⟪polarization k p, polarization l q⟫) * ∫ x, trig k s x * trig l t x := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      simp only [wave, real_inner_smul_left, real_inner_smul_right]
      linear_combination trig k s x * trig l t x * ⟪polarization k p, polarization l q⟫ *
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    _ = _ := by
      rw [trig_inner k l hn]
      by_cases he : k = l
      · subst l
        rw [orthonormal_iff_ite.mp (orthonormal_polarization k hk) p q]
        split_ifs <;> simp_all
      · simp [he]

/-- The selected code represents the actual physical trigonometric vector
field in the Polish space of smooth periodic solenoidal data. -/
def codedWave (k : Frequency) (hk : k ≠ 0) (p : Fin 2) (s : Bool) :
    Measureman.periodicSmoothData 3 :=
  (Measureman.existsUnique_periodicSmoothData _ (wave_admissible k hk p s)).exists.choose

theorem codedWave_field (k : Frequency) (hk : k ≠ 0) (p : Fin 2) (s : Bool) :
    ⇑(codedWave k hk p s).val.1 = wave k p s :=
  (Measureman.existsUnique_periodicSmoothData _ (wave_admissible k hk p s)).exists.choose_spec

theorem codedWave_lift (k : Frequency) (hk : k ≠ 0) (p : Fin 2) (s : Bool) (x : Vector) :
    (codedWave k hk p s).val.2.1 x = wave k p s (Periodic.quotientPoint x) :=
  ((codedWave k hk p s).property.2.1 x).trans (congrFun (codedWave_field k hk p s) _)

/-- Reading a real polarized sine or cosine coefficient from its complex
character is a bounded real-linear operation. -/
private def readout (v : Vector) (s : Bool) : ℂ →L[ℝ] Vector :=
  (ContinuousLinearMap.toSpanSingleton ℝ (Real.sqrt 2 • v)).comp
    (if s then Complex.imCLM else Complex.reCLM)

private theorem readout_bound (v : Vector) (hv : ‖v‖ = 1) (s : Bool) :
    ‖readout v s‖ ≤ Real.sqrt 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro z
  cases s <;> simp only [readout, Bool.false_eq_true, if_false, if_true,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, norm_smul, hv, mul_one, Real.norm_of_nonneg
      (Real.sqrt_nonneg _), Real.norm_eq_abs]
  · exact (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z) (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _)
  · exact (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm z) (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _)

private theorem lift_as_character (k : Frequency) (p : Fin 2) (s : Bool) :
    (fun x : Vector => wave k p s (Periodic.quotientPoint x)) =
      readout (polarization k p) s ∘ PhysicalFourierSynthesis.fourierCharacter k := by
  funext x
  cases s <;> simp [wave, trig, readout, PhysicalFourierSynthesis.character_eq_torus,
    smul_smul, mul_comm]

theorem codedWave_field_norm (k : Frequency) (hk : k ≠ 0) (p : Fin 2) (s : Bool)
    (x : Periodic.Torus 3) : ‖(codedWave k hk p s).val.1 x‖ ≤ Real.sqrt 2 := by
  obtain ⟨y, rfl⟩ := Measureman.periodic_quotientPoint_surjective 3 x
  rw [congrFun (codedWave_field k hk p s) _, congrFun (lift_as_character k p s) y]
  exact ((readout _ s).le_opNorm _).trans (by
    rw [PhysicalFourierSynthesis.fourierCharacter_norm, mul_one]
    exact readout_bound _ ((orthonormal_polarization k hk).1 p) s)

private theorem character_jet_bound (n : ℕ) (k : Frequency) (x : Vector) :
    ‖iteratedFDeriv ℝ n (PhysicalFourierSynthesis.fourierCharacter k) x‖ ≤
      ‖PhysicalFourierSynthesis.phase k‖ ^ n := by
  let f := PhysicalFourierSynthesis.fourierCharacter k
  let L := (ContinuousLinearMap.toSpanSingleton ℂ (PhysicalFourierSynthesis.phase k)).restrictScalars ℝ
  have hd : fderiv ℝ f = L ∘ f :=
    funext fun y => (PhysicalFourierSynthesis.fourierCharacter_hasFDerivAt k y).fderiv
  have hL : ‖L‖ ≤ ‖PhysicalFourierSynthesis.phase k‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro z
    change ‖z • PhysicalFourierSynthesis.phase k‖ ≤ _
    rw [norm_smul, mul_comm]
  induction n with
  | zero => simp [norm_iteratedFDeriv_zero, PhysicalFourierSynthesis.fourierCharacter_norm]
  | succ n ih =>
    change ‖iteratedFDeriv ℝ (n + 1) f x‖ ≤ _
    rw [← norm_iteratedFDeriv_fderiv, hd]
    calc
      _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ n f x‖ := L.norm_iteratedFDeriv_comp_left
        (PhysicalFourierSynthesis.fourierCharacter_contDiff k).contDiffAt (WithTop.coe_le_coe.mpr le_top)
      _ ≤ ‖PhysicalFourierSynthesis.phase k‖ * ‖PhysicalFourierSynthesis.phase k‖ ^ n :=
        mul_le_mul hL ih (norm_nonneg _) (norm_nonneg _)
      _ = _ := pow_succ' _ _ |>.symm

/-- A common jet constant for every lattice frequency, polarization and phase. -/
def jetConstant (n : ℕ) : ℝ := Real.sqrt 2 * (4 * PhysicalFourierSynthesis.phaseConstant 3) ^ n

private theorem phase_bound (k : Frequency) :
    ‖PhysicalFourierSynthesis.phase k‖ ≤ (4 * PhysicalFourierSynthesis.phaseConstant 3) *
      (1 + 4 * Real.pi ^ 2 * ∑ i, (k i : ℝ) ^ 2) := by
  have hc : 0 ≤ PhysicalFourierSynthesis.phaseConstant 3 := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hs : (∑ i, |(k i : ℝ)|) ≤ ∑ i, (1 + (k i : ℝ)^2) := by
    apply Finset.sum_le_sum
    intro i _
    nlinarith [sq_nonneg (|(k i : ℝ)| - 1), sq_abs (k i : ℝ), sq_nonneg (k i : ℝ)]
  have hk : 0 ≤ ∑ i, (k i : ℝ)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat, mul_one] at hs
  have hπ : 1 ≤ 4 * Real.pi^2 := by nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi - 3)]
  have hw := mul_le_mul_of_nonneg_right hπ hk
  calc
    _ ≤ _ := PhysicalFourierSynthesis.phase_norm_le k
    _ ≤ PhysicalFourierSynthesis.phaseConstant 3 * (4 * (1 + 4 * Real.pi^2 * ∑ i, (k i : ℝ)^2)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hc
    _ = _ := by ring

/-- All physical jet bounds hold globally in the Euclidean lift. The
frequency weight is the squared periodic Sobolev weight used by the fixed law. -/
theorem codedWave_jet_norm (n : ℕ) (k : Frequency) (hk : k ≠ 0) (p : Fin 2) (s : Bool) (x : Vector) :
    ‖(codedWave k hk p s).val.2.2 n x‖ ≤ jetConstant n * (1 + 4 * Real.pi^2 * ∑ i, (k i : ℝ)^2)^n := by
  let z := codedWave k hk p s
  have hjet := z.property.1.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := n)
    (WithTop.coe_le_coe.mpr le_top) uniqueDiffOn_univ (Set.mem_univ x)
  have heq : ⇑z.val.2.1 = readout (polarization k p) s ∘ PhysicalFourierSynthesis.fourierCharacter k :=
    (funext (codedWave_lift k hk p s)).trans (lift_as_character k p s)
  change ‖z.val.2.2 n x‖ ≤ _
  rw [hjet, iteratedFDerivWithin_univ, heq]
  calc
    _ ≤ _ := (readout _ s).norm_iteratedFDeriv_comp_left
      (PhysicalFourierSynthesis.fourierCharacter_contDiff k).contDiffAt (WithTop.coe_le_coe.mpr le_top)
    _ ≤ Real.sqrt 2 * ‖PhysicalFourierSynthesis.phase k‖ ^ n :=
      mul_le_mul (readout_bound _ ((orthonormal_polarization k hk).1 p) s)
        (character_jet_bound n k x) (norm_nonneg _) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt 2 * ((4 * PhysicalFourierSynthesis.phaseConstant 3) *
        (1 + 4 * Real.pi^2 * ∑ i, (k i : ℝ)^2))^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (phase_bound k) n) (Real.sqrt_nonneg _)
    _ = _ := by simp only [mul_pow, jetConstant, mul_assoc]

/-- Supremum norm of the physical continuous field. -/
theorem codedWave_sup_norm (k : Frequency) (hk : k ≠ 0) (p : Fin 2) (s : Bool) :
    ‖(codedWave k hk p s).val.1‖ ≤ Real.sqrt 2 :=
  (ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).mpr (codedWave_field_norm k hk p s)

/-- The physical smooth code at precisely the coordinate of the fixed
Gaussian coefficient family. -/
def gaussianMode (j : TorusGaussian.Index) : Measureman.periodicSmoothData 3 :=
  codedWave j.1.val (TorusGaussian.freq_ne_zero j.1) j.2.1 j.2.2

theorem gaussianMode_sup_norm (j : TorusGaussian.Index) :
    ‖(gaussianMode j).val.1‖ ≤ Real.sqrt 2 := codedWave_sup_norm _ _ _ _

theorem gaussianMode_jet_norm (n : ℕ) (j : TorusGaussian.Index) (x : Vector) :
    ‖(gaussianMode j).val.2.2 n x‖ ≤
      jetConstant n * (1 + 4 * Real.pi ^ 2 * TorusGaussian.normSq j.1.val)^n :=
  codedWave_jet_norm n _ _ _ _ x

theorem gaussianMode_inner (j h : TorusGaussian.Index) :
    (∫ x, ⟪(gaussianMode j).val.1 x, (gaussianMode h).val.1 x⟫) =
      if j = h then 1 else 0 := by
  obtain ⟨k, p, s⟩ := j
  obtain ⟨l, q, t⟩ := h
  change (∫ x, ⟪(codedWave k.val _ p s).val.1 x, (codedWave l.val _ q t).val.1 x⟫) = _
  rw [codedWave_field, codedWave_field, integral_inner_wave _ _ (TorusGaussian.freq_ne_zero k)
    (TorusGaussian.positive_add_ne_zero k.property l.property)]
  simp [Prod.ext_iff, Subtype.ext_iff]

#print axioms gaussianMode_sup_norm
#print axioms gaussianMode_jet_norm
#print axioms gaussianMode_inner


#print axioms codedWave_field
#print axioms codedWave_field_norm
#print axioms codedWave_jet_norm

#print axioms polarizationBasis_apply
#print axioms integral_inner_wave

#print axioms wave_admissible

#print axioms direction_perp
#print axioms orthonormal_polarization

end
end StrongMeasureman.TorusModes
