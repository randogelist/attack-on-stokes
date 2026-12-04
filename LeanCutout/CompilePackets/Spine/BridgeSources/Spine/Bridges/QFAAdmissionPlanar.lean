import Spine.Bridges.QFAAdmissionLowDimensions
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # O1/M2: planar low-frequency exhaustion

For the exact native Fourier transform, prove smallness of the initial
low-frequency energy as the ball shrinks and a viscosity-weighted
spectral splitting estimate. Integrate the resulting lower bound on
dissipation over [1,T] if the planar critical charge stays large.
The divergent logarithmic integral eliminates the need for a
differential energy equality or an asymptotic decay theorem.

The remaining PDE port is the fixed-ball low-frequency estimate from
the native weak momentum equation. It is stated explicitly and is not
proved by the scalar argument. The same-path gradient calibration and
Plancherel estimates come from the preceding proof candidates.
No full planar admission or A-tier certification is claimed yet.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.QFAAdmissionPlanar

open MeasureTheory Set Filter
open scoped ENNReal Interval Topology
open D3_QFB.EnergyPath WeakQFDimensional DimensionalGGHMMSM
open QFAAdmissionO1 QFAAdmissionGradient QFAAdmissionLowDimensions

noncomputable section

def lowSet (d : ℕ) (k : ℝ) : Set (Vec d) :=
  {ξ | radius ξ ^ 2 ≤ k}

theorem measurable_lowSet (d : ℕ) (k : ℝ) :
    MeasurableSet (lowSet d k) := by
  apply measurableSet_le _ measurable_const
  have h : Continuous (radius (d:=d)) := by unfold radius; fun_prop
  exact (h.pow 2).measurable

def lowSq (d : ℕ) (a : Field (euclidean d)) (k : ℝ) : ℝ≥0∞ :=
  ∫⁻ ξ in lowSet d k, density d 0 a ξ

theorem lowSq_mono (d : ℕ) (a : Field (euclidean d)) {k l : ℝ}
    (h : k ≤ l) : lowSq d a k ≤ lowSq d a l :=
  lintegral_mono_set (fun _ hx => (show radius _ ^ 2 ≤ k from hx).trans h)

/-- The kinetic energy above the ball costs at least k times that
energy in first-derivative dissipation, also for infinite moments. -/
theorem weighted_energy_split (d : ℕ) (a : Field (euclidean d))
    {k : ℝ} (hk : 0 ≤ k) :
    ENNReal.ofReal k * wholeSq d 0 a ≤
      ENNReal.ofReal k * lowSq d a k + wholeSq d 2 a := by
  let L := lowSet d k
  have hm : MeasurableSet L := measurable_lowSet d k
  have split : wholeSq d 0 a =
      lowSq d a k + ∫⁻ ξ in Lᶜ, density d 0 a ξ := by
    exact (lintegral_add_compl (density d 0 a) hm).symm
  have high : ENNReal.ofReal k * (∫⁻ ξ in Lᶜ, density d 0 a ξ) ≤
      wholeSq d 2 a := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc
      _ ≤ ∫⁻ ξ in Lᶜ, density d 2 a ξ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hm.compl] with ξ hξ
        have h : k ≤ radius ξ ^ 2 :=
          le_of_lt (lt_of_not_ge (show ¬ radius ξ ^ 2 ≤ k from hξ))
        unfold density
        rw [← ENNReal.ofReal_mul hk]
        apply ENNReal.ofReal_le_ofReal
        simp only [pow_zero, one_mul]
        exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
      _ ≤ wholeSq d 2 a :=
        lintegral_mono' Measure.restrict_le_self le_rfl
  rw [split, mul_add]
  exact add_le_add le_rfl high

/-- An arbitrary finite-energy planar datum has arbitrarily small
low-frequency energy; no L1 initial datum assumption is needed. -/
theorem planar_lowSq_small (a : Field (euclidean 2)) {ε : ℝ}
    (hε : 0 < ε) : ∃ k : ℝ, 0 < k ∧ lowSq 2 a k < ENNReal.ofReal ε := by
  let μ : Measure (Vec 2) := volume.withDensity (density 2 0 a)
  let k (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let L (n : ℕ) : Set (Vec 2) := lowSet 2 (k n)
  have hk (n : ℕ) : 0 < k n := by dsimp [k]; positivity
  have hm (n : ℕ) : MeasurableSet (L n) := measurable_lowSet 2 (k n)
  have hμ (n : ℕ) : μ (L n) = lowSq 2 a (k n) := by
    exact withDensity_apply _ (hm n)
  have anti : Antitone L := by
    intro i j hij ξ hx
    have hc : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    have hkj : k j ≤ k i := by
      dsimp [k]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    exact (show radius ξ ^ 2 ≤ k j from hx).trans hkj
  have cap : μ (L 0) ≤ wholeSq 2 0 a := by
    rw [hμ]
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  have fin : μ (L 0) ≠ ⊤ := by
    rw [wholeSq_zero] at cap
    exact (cap.trans_lt ENNReal.ofReal_lt_top).ne
  have inter : (⋂ n, L n) = ({0} : Set (Vec 2)) := by
    ext ξ
    simp only [mem_iInter, mem_singleton_iff]
    constructor
    · intro h
      by_contra hn
      have hnorm : 0 < ‖ξ‖ := norm_pos_iff.mpr hn
      have hp : 0 < radius ξ ^ 2 := by
        unfold radius
        positivity
      obtain ⟨n, hn'⟩ := exists_nat_gt (1 / (radius ξ ^ 2))
      have hb : radius ξ ^ 2 ≤ 1 / ((n : ℝ) + 1) := h n
      have hb' := (le_div_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mp hb
      have hh := (div_lt_iff₀ hp).mp hn'
      nlinarith only [hb', hh, hp]
    · rintro rfl n
      change radius (0 : Vec 2) ^ 2 ≤ k n
      simpa [radius] using (hk n).le
  have hzero : μ ({0} : Set (Vec 2)) = 0 := by
    exact (withDensity_absolutelyContinuous volume (density 2 0 a))
      (measure_singleton (0 : Vec 2))
  have tend := tendsto_measure_iInter_atTop (μ:=μ)
    (fun n => (hm n).nullMeasurableSet) anti ⟨0, fin⟩
  rw [inter, hzero] at tend
  have ev : ∀ᶠ n : ℕ in atTop, μ (L n) < ENNReal.ofReal ε :=
    (tendsto_order.mp tend).2 _ (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨n, hn⟩ := eventually_atTop.mp ev
  have hs : μ (L n) < ENNReal.ofReal ε := hn n le_rfl
  rw [hμ] at hs
  exact ⟨k n, hk n, hs⟩

/-- The outstanding native weak-momentum estimate on every original
planar energy path. The constant may depend on the initial datum and
viscosity but not on the selected path, time or radius.
On paper: test with low-pass solenoidal L2 fields, integrate the
viscous term by parts once, and use the planar Bernstein estimate
||grad phi||_infty <= C k ||phi||_2. Extending the compact-test
identity to these fields is a separate native proof obligation. -/
def LowBandControl (ν : ℝ) : Prop :=
  ∀ a : Field (euclidean 2), Admissible (euclidean 2) a →
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ (p : LHPath (euclidean 2) ν a) (t k : ℝ),
        0 ≤ t → 0 < k →
          lowSq 2 (p.1 t) k ≤ 2 * lowSq 2 a k +
            ENNReal.ofReal (A * (t*k)^2)

/-- The explicit shrinking-ball estimate implies a uniform small
low-frequency charge on the hyperbolic clock k(t)=κ/t, t>=1. -/
theorem small_clock_of_lowBand {ν : ℝ} {a : Field (euclidean 2)}
    {A η : ℝ} (hA : 0 ≤ A) (hη : 0 < η)
    (band : ∀ (p : LHPath (euclidean 2) ν a) (t k : ℝ),
      0 ≤ t → 0 < k →
        lowSq 2 (p.1 t) k ≤ 2*lowSq 2 a k + ENNReal.ofReal (A*(t*k)^2)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (p : LHPath (euclidean 2) ν a) (t : ℝ),
      1 ≤ t → lowSq 2 (p.1 t) (κ/t) ≤ ENNReal.ofReal (η/2) := by
  obtain ⟨k, hk, hs⟩ := planar_lowSq_small a (show 0 < η/8 by positivity)
  let κ := min k (min 1 ((η/4)/(A+1)))
  have hp : 0 < κ := by dsimp [κ]; positivity
  have hk' : κ ≤ k := min_le_left _ _
  have h1 : κ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have h2 : κ ≤ (η/4)/(A+1) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have cap : A*κ^2 ≤ η/4 := by
    calc
      _ ≤ A*κ := mul_le_mul_of_nonneg_left
        (by nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr h1)]) hA
      _ ≤ (A+1)*κ := mul_le_mul_of_nonneg_right (by linarith) hp.le
      _ = κ*(A+1) := mul_comm _ _
      _ ≤ η/4 := (le_div_iff₀ (by positivity)).mp h2
  refine ⟨κ, hp, ?_⟩
  intro p t ht
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have hkpos : 0 < κ/t := by positivity
  have hle : κ/t ≤ k :=
    (div_le_self hp.le ht).trans hk'
  have eq : t*(κ/t) = κ := by field_simp [ht'.ne']
  calc
    _ ≤ 2*lowSq 2 a (κ/t) + ENNReal.ofReal (A*(t*(κ/t))^2) :=
      band p t (zero_le_one.trans ht) hkpos
    _ ≤ 2*ENNReal.ofReal (η/8) + ENNReal.ofReal (η/4) := by
      rw [eq]
      exact add_le_add
        (mul_le_mul_left' ((lowSq_mono 2 a hle).trans hs.le) _)
        (ENNReal.ofReal_le_ofReal cap)
    _ = ENNReal.ofReal (η/2) := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1 <;> ring

/-- If every path has uniformly small low-frequency energy on the
hyperbolic clock, the native energy budget forces an admission time
on one finite common horizon. No differential energy equation and
no measurability premise for a variable Fourier ball are used. -/
theorem QFA2_operator_of_small_clock {ν : ℝ} (hν : 0 < ν)
    (a : Field (euclidean 2)) {κ η : ℝ} (hκ : 0 < κ) (hη : 0 < η)
    (low : ∀ (p : LHPath (euclidean 2) ν a) (t : ℝ),
      1 ≤ t → lowSq 2 (p.1 t) (κ/t) ≤ ENNReal.ofReal (η/2)) :
    ∃ T : ℝ, 0 < T ∧ Q (euclidean 2) (wholeSq 2 0) ν T a ≤ ENNReal.ofReal η := by
  let B : ℝ := ‖a‖^2/(2*ν)
  let c : ℝ := κ*(η/2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  let T := Real.exp ((B+1)/c)
  have hT : 1 < T := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by positivity : 0 < (B+1)/c)
  have hT0 := zero_lt_one.trans hT
  refine ⟨T, hT0, ?_⟩
  unfold Q
  apply iSup_le
  intro p
  let e := essInf (fun t => wholeSq 2 0 (p.1 t)) (volume.restrict (Ioo (0:ℝ) T))
  change e ≤ ENNReal.ofReal η
  by_contra! hbad
  have he : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) T),
      ENNReal.ofReal η ≤ wholeSq 2 0 (p.1 t) :=
    ae_essInf_le.mono (fun _ ht => hbad.le.trans ht)
  let D := dissip (euclidean 2) p.2.grad
  have hn (t : ℝ) : 0 ≤ D t :=
    integral_nonneg (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have s0 : Ioo (1:ℝ) T ⊆ Ioo 0 T :=
    fun _ ht => ⟨zero_lt_one.trans ht.1, ht.2⟩
  have s1 : Ioo (1:ℝ) T ⊆ Ici 0 :=
    fun _ ht => (zero_lt_one.trans ht.1).le
  have s2 : Ioo (1:ℝ) T ⊆ Icc 0 T :=
    fun _ ht => ⟨(zero_lt_one.trans ht.1).le, ht.2.le⟩
  have cal := (gradientCalibration 2 ν a p).filter_mono
    (ae_mono (Measure.restrict_mono s1 le_rfl))
  have lower : ∀ᵐ t ∂volume.restrict (Ioo (1:ℝ) T), c*(1/t) ≤ D t := by
    filter_upwards [he.filter_mono (ae_mono (Measure.restrict_mono s0 le_rfl)),
      cal, ae_restrict_mem measurableSet_Ioo] with t ht hg htI
    have ht0 : 0 < t := zero_lt_one.trans htI.1
    have hk : 0 ≤ κ/t := by positivity
    have left : ENNReal.ofReal ((κ/t)*η) ≤
        ENNReal.ofReal ((κ/t)*(η/2) + D t) := by
      calc
        _ = ENNReal.ofReal (κ/t) * ENNReal.ofReal η := ENNReal.ofReal_mul hk
        _ ≤ ENNReal.ofReal (κ/t) * wholeSq 2 0 (p.1 t) := mul_le_mul_left' ht _
        _ ≤ ENNReal.ofReal (κ/t) * lowSq 2 (p.1 t) (κ/t) + wholeSq 2 2 (p.1 t) :=
          weighted_energy_split 2 _ hk
        _ ≤ ENNReal.ofReal (κ/t) * ENNReal.ofReal (η/2) + ENNReal.ofReal (D t) :=
          add_le_add (mul_le_mul_left' (low p t htI.1.le) _) hg
        _ = _ := by
          rw [← ENNReal.ofReal_mul hk, ← ENNReal.ofReal_add (by positivity) (hn t)]
    have hreal := (ENNReal.ofReal_le_ofReal_iff
      (add_nonneg (by positivity) (hn t))).mp left
    have eq : c*(1/t) = (κ/t)*(η/2) := by dsimp [c]; ring
    rw [eq]
    linarith only [hreal]
  have hcont : ContinuousOn (fun t : ℝ => c*(1/t)) (Icc 1 T) :=
    continuousOn_const.mul
      (continuousOn_const.div continuousOn_id (fun t ht => (zero_lt_one.trans_le ht.1).ne'))
  have hi := (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hd := p.2.finiteDissipation T hT0.le
  have hd' := hd.mono_set s2
  have bound : (∫ t in Ioo (1:ℝ) T, c*(1/t)) ≤ ∫ t in Ioo (1:ℝ) T, D t :=
    setIntegral_mono_ae_restrict hi hd' lower
  have sub : (∫ t in Ioo (1:ℝ) T, D t) ≤ ∫ t in Icc (0:ℝ) T, D t :=
    setIntegral_mono_set hd (.of_forall hn) (.of_forall fun _ h => s2 h)
  have total : (∫ t in Icc (0:ℝ) T, D t) ≤ B := by
    dsimp [B]
    apply (le_div_iff₀ (by positivity : 0 < 2*ν)).mpr
    have energy := p.2.energy T hT0.le
    change ‖p.1 T‖^2 + 2*ν*(∫ t in Icc (0:ℝ) T, D t) ≤ ‖a‖^2 at energy
    linarith only [energy, sq_nonneg ‖p.1 T‖]
  have exactIntegral : (∫ t in Ioo (1:ℝ) T, c*(1/t)) = B+1 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_const_mul, integral_one_div_of_pos zero_lt_one hT0, div_one]
    dsimp [T]
    rw [Real.log_exp]
    field_simp [hc.ne']
  have hcontra := bound.trans (sub.trans total)
  rw [exactIntegral] at hcontra
  linarith only [hcontra]

/-- Receiving bridge for the remaining planar momentum port.
The threshold and the quantifiers are the frozen MMSM ones. -/
theorem QFA2_admission_of_lowBand {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν)
    (band : LowBandControl ν) :
    HilbertAdmission (euclidean 2) (wholeSq 2 0) D ν := by
  intro a ha
  let η := (ν/(2*D))^2/2
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨A, hA, hband⟩ := band a ha
  obtain ⟨κ, hκ, hlow⟩ := small_clock_of_lowBand hA hη hband
  obtain ⟨T, hT, hQ⟩ := QFA2_operator_of_small_clock hν a hκ hη hlow
  refine ⟨T, hT, hQ.trans_lt ?_⟩
  unfold criticalThreshold
  apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
  dsimp [η]
  nlinarith only [show 0 < (ν/(2*D))^2 by positivity]

#check @weighted_energy_split
#check @planar_lowSq_small
#check @QFA2_operator_of_small_clock
#check @QFA2_admission_of_lowBand

end
end AttackOnStokes.Bridges.QFAAdmissionPlanar
