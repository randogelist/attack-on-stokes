import Spine.Bridges.DimensionalGGHMMSM
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # O1: Euclidean critical admission, native receiving estimates

Strict proof targets: the extended Fourier cutoff estimate and the uniform
essential-infimum averaging inequality. Both use the exact physical charge
and retain divergent moments as infinity. The physical gradient budget
uses the original weak witness, not a freely selected Fourier path.

The dimension-four admission corollary still requires the actual
weak-gradient/Plancherel identification. The high-dimensional tail bound
and planar decay are separate obligations. No full O1 closure or A-tier
certification is asserted by this source.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.QFAAdmissionO1

open MeasureTheory Set Filter
open scoped ENNReal Topology
open D3_QFB.EnergyPath WeakQFDimensional DimensionalGGHMMSM

noncomputable section

def radius {d : ℕ} (ξ : Vec d) : ℝ := 2 * Real.pi * ‖ξ‖

theorem radius_nonneg {d : ℕ} (ξ : Vec d) : 0 ≤ radius ξ := by
  unfold radius
  positivity

def density (d m : ℕ) (a : Field (euclidean d)) (ξ : Vec d) : ℝ≥0∞ :=
  ENNReal.ofReal (radius ξ ^ m * ‖wholeFourier d a ξ‖^2)

def highMoment (d m : ℕ) (a : Field (euclidean d)) (K : ℝ) : ℝ≥0∞ :=
  ∫⁻ ξ in {ξ : Vec d | K < radius ξ}, density d m a ξ

/-- Exact cutoff splitting, without any finiteness assumption on the
higher-order moment. Taking q=d-4 gives the critical charge for d>=4. -/
theorem wholeSq_le_cutoff (d q : ℕ) (a : Field (euclidean d))
    {K : ℝ} (hK : 0 ≤ K) :
    wholeSq d (q+2) a ≤ ENNReal.ofReal (K^q) * wholeSq d 2 a +
      highMoment d (q+2) a K := by
  let L : Set (Vec d) := {ξ | radius ξ ≤ K}
  have hm : MeasurableSet L := by
    apply measurableSet_le _ measurable_const
    unfold radius
    exact measurable_const.mul continuous_norm.measurable
  have hc : Lᶜ = {ξ : Vec d | K < radius ξ} := by
    ext ξ
    simp [L, not_le]
  have split : wholeSq d (q+2) a =
      (∫⁻ ξ in L, density d (q+2) a ξ) + highMoment d (q+2) a K := by
    change (∫⁻ ξ, density d (q+2) a ξ) = _
    rw [← lintegral_add_compl (density d (q+2) a) hm, hc] <;> rfl
  rw [split]
  refine add_le_add ?_ le_rfl
  calc
    (∫⁻ ξ in L, density d (q+2) a ξ) ≤
        ∫⁻ ξ in L, ENNReal.ofReal (K^q) * density d 2 a ξ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hm] with ξ hξ
      have hξ' : radius ξ ≤ K := hξ
      unfold density
      rw [← ENNReal.ofReal_mul (pow_nonneg hK q)]
      apply ENNReal.ofReal_le_ofReal
      rw [pow_add, mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (radius_nonneg ξ) hξ' q)
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = ENNReal.ofReal (K^q) * (∫⁻ ξ in L, density d 2 a ξ) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (K^q) * wholeSq d 2 a := by
      apply mul_le_mul_right
      exact lintegral_mono' (Measure.restrict_le_self) le_rfl

section Time

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    (M : Space d Ω)

/-- Uniform integral bounds give a uniform bound on the actual operator
Q, not merely the existence of an isolated good time. -/
theorem Q_le_of_mean (W : Field M → ℝ≥0∞) {ν T : ℝ}
    {a : Field M} {B : ℝ≥0∞} (hT : 0 < T)
    (budget : ∀ p : LHPath M ν a,
      (∫⁻ t in Ioo (0:ℝ) T, W (p.1 t)) ≤ B * ENNReal.ofReal T) :
    Q M W ν T a ≤ B := by
  unfold Q
  apply iSup_le
  intro p
  let I := Ioo (0:ℝ) T
  let e := essInf (fun t => W (p.1 t)) (volume.restrict I)
  change e ≤ B
  have low : (∀ᵐ t ∂volume.restrict I, e ≤ W (p.1 t)) := ae_essInf_le
  have bound : e * ENNReal.ofReal T ≤ B * ENNReal.ofReal T := by
    calc
      e * ENNReal.ofReal T = ∫⁻ _ in I, e := by
        rw [lintegral_const, Measure.restrict_apply_univ]
        simp [I, Real.volume_Ioo]
      _ ≤ ∫⁻ t in I, W (p.1 t) := lintegral_mono_ae low
      _ ≤ B * ENNReal.ofReal T := budget p
  by_contra! h
  have strict := ENNReal.mul_lt_mul_left
    (ne_of_gt (ENNReal.ofReal_pos.mpr hT)) ENNReal.ofReal_ne_top h
  exact (not_lt_of_ge bound) strict

/-- Native energy dissipation in the extended integral on an open interval.
There is no gradient-spectrum identification premise in this lemma. -/
theorem gradient_lintegral_budget {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T)
    {a : Field M} (p : LHPath M ν a) :
    (∫⁻ t in Ioo (0:ℝ) T, ENNReal.ofReal (dissip M p.2.grad t)) ≤
      ENNReal.ofReal (‖a‖^2 / (2*ν)) := by
  have hn (t : ℝ) : 0 ≤ dissip M p.2.grad t :=
    integral_nonneg (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hi := p.2.finiteDissipation T hT.le
  have hi' := hi.mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi' (Filter.Eventually.of_forall hn)]
  apply ENNReal.ofReal_le_ofReal
  have sub : (∫ t in Ioo (0:ℝ) T, dissip M p.2.grad t) ≤
      ∫ t in Icc (0:ℝ) T, dissip M p.2.grad t :=
    setIntegral_mono_set hi (.of_forall hn) (.of_forall fun _ h => Ioo_subset_Icc_self h)
  apply (le_div_iff₀ (by positivity : 0 < 2*ν)).mpr
  have e := p.2.energy T hT.le
  linarith only [mul_le_mul_of_nonneg_left sub (show 0 ≤ 2*ν by positivity),
    e, sq_nonneg ‖p.1 T‖]

end Time

/-- The outstanding native identification for the dimension-four case.
It refers to the actual Fourier transform and the very same weak gradient. -/
def GradientCalibration (d : ℕ) (ν : ℝ) : Prop :=
  ∀ (a : Field (euclidean d)) (p : LHPath (euclidean d) ν a),
    ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)),
      wholeSq d 2 (p.1 t) ≤ ENNReal.ofReal (dissip (euclidean d) p.2.grad t)

/-- Quantitative uniform QFA4 cutoff, using only the actual gradient
calibration and the physical energy inequality. -/
theorem QFA4_operator_of_gradientCalibration {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T)
    (calibrated : GradientCalibration 4 ν) (a : Field (euclidean 4)) :
    Q (euclidean 4) (wholeSq 4 2) ν T a ≤
      ENNReal.ofReal (‖a‖^2 / (2*ν*T)) := by
  apply Q_le_of_mean (euclidean 4) (wholeSq 4 2) hT
  intro p
  have hsub : Ioo (0 : ℝ) T ⊆ Ici 0 := fun _ ht => ht.1.le
  have hmeasure : (volume : Measure ℝ).restrict (Ioo 0 T) ≤ volume.restrict (Ici 0) :=
    Measure.restrict_mono hsub le_rfl
  have h : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      wholeSq 4 2 (p.1 t) ≤ ENNReal.ofReal (dissip (euclidean 4) p.2.grad t) :=
    (calibrated a p).filter_mono (ae_mono hmeasure)
  calc
    (∫⁻ t in Ioo (0:ℝ) T, wholeSq 4 2 (p.1 t)) ≤
        ∫⁻ t in Ioo (0:ℝ) T, ENNReal.ofReal (dissip (euclidean 4) p.2.grad t) :=
      lintegral_mono_ae h
    _ ≤ ENNReal.ofReal (‖a‖^2/(2*ν)) :=
      gradient_lintegral_budget (euclidean 4) hν hT p
    _ = ENNReal.ofReal (‖a‖^2/(2*ν*T)) * ENNReal.ofReal T := by
      rw [← ENNReal.ofReal_mul' hT.le]
      congr 1
      field_simp [hν.ne',hT.ne']

#check @wholeSq_le_cutoff
#check @Q_le_of_mean
#check @gradient_lintegral_budget
#check @QFA4_operator_of_gradientCalibration

end
end AttackOnStokes.Bridges.QFAAdmissionO1
