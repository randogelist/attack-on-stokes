import Spine.Bridges.QFAAdmissionGradient
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # O1/M3: necessary supercritical concentration on original weak paths

The extended Fourier cutoff and the physical gradient budget imply a
necessary obstruction to uniform admission. A path witnessing a large
essential infimum must carry a persistent high-frequency critical
charge. The positive deficit below an arbitrary finite threshold has
a controlled time integral. No finiteness of the critical moment is
assumed, and no measurability of the higher Fourier charge is needed
for the deficit inequality.

A second form measures the exceptional times using only the actual
weighted gradient cost, which is a.e. measurable. The high charge is
large a.e. outside this exceptional set. This is a necessary
condition, NOT a proof that the nonlinear equation excludes it.

All declarations are source candidates pending native validation.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.QFAAdmissionSupercritical

open MeasureTheory Set Filter
open scoped ENNReal Topology
open D3_QFB.EnergyPath WeakQFDimensional DimensionalGGHMMSM
open QFAAdmissionO1 QFAAdmissionGradient

noncomputable section

/-- The order of quantifiers is the actual one in Q. A strict lower
bound on the supremum yields one path with a large essential infimum.
No assertion of attainment of the supremum is needed. -/
theorem path_of_large_Q {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] [TopologicalSpace Ω] (M : Space d Ω)
    (W : Field M → ℝ≥0∞) {ν T : ℝ} {a : Field M} {θ : ℝ≥0∞}
    (h : θ < Q M W ν T a) :
    ∃ p : LHPath M ν a,
      ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) T), θ ≤ W (p.1 t) := by
  let f (p : LHPath M ν a) :=
    essInf (fun t => W (p.1 t)) (volume.restrict (Ioo (0:ℝ) T))
  have hex : ∃ p : LHPath M ν a, θ < f p := by
    by_contra! hn
    have hu : Q M W ν T a ≤ θ := iSup_le hn
    exact (not_lt_of_ge hu) h
  obtain ⟨p,hp⟩ := hex
  have he : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) T), f p ≤ W (p.1 t) :=
    ae_essInf_le
  exact ⟨p,he.mono fun _ ht => hp.le.trans ht⟩

section Physical

variable {d : ℕ} {ν : ℝ} {a : Field (euclidean d)}

/-- This controls the low critical spectrum using the very same
physical dissipation appearing in the original weak witness. -/
def lowCost (p : LHPath (euclidean d) ν a) (K t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (K^(d-4)) * ENNReal.ofReal (dissip (euclidean d) p.2.grad t)

def lowBudget (d : ℕ) (ν K : ℝ) (a : Field (euclidean d)) : ℝ≥0∞ :=
  ENNReal.ofReal (K^(d-4)*(‖a‖^2/(2*ν)))

theorem lowCost_budget (hν : 0 < ν) (p : LHPath (euclidean d) ν a)
    {K T : ℝ} (hK : 0 ≤ K) (hT : 0 < T) :
    (∫⁻ t in Ioo (0:ℝ) T, lowCost p K t) ≤ lowBudget d ν K a := by
  unfold lowCost lowBudget
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ENNReal.ofReal_mul (pow_nonneg hK _)]
  exact mul_le_mul_right (gradient_lintegral_budget (euclidean d) hν hT p) _

theorem lowCost_measurable (p : LHPath (euclidean d) ν a) (K : ℝ)
    {T : ℝ} (hT : 0 < T) :
    AEMeasurable (lowCost p K) (volume.restrict (Ioo (0:ℝ) T)) := by
  have hi := (p.2.finiteDissipation T hT.le).mono_set Ioo_subset_Icc_self
  unfold lowCost
  exact aemeasurable_const.mul
    (ENNReal.continuous_ofReal.measurable.comp_aemeasurable hi.aemeasurable)

/-- Exact extended spectral splitting on a.e. physical energy times. -/
theorem critical_split_ae (hd : 4 ≤ d)
    (p : LHPath (euclidean d) ν a) {T K : ℝ} (hK : 0 ≤ K) :
    ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) T),
      wholeSq d (d-2) (p.1 t) ≤ lowCost p K t +
        highMoment d (d-2) (p.1 t) K := by
  have he := (gradientCalibration d ν a p).filter_mono
    (ae_mono (Measure.restrict_mono
      (show Ioo (0:ℝ) T ⊆ Ici 0 from fun _ ht => ht.1.le) le_rfl))
  filter_upwards [he] with t ht
  have h := wholeSq_le_cutoff d (d-4) (p.1 t) hK
  rw [show d-4+2 = d-2 by omega] at h
  exact h.trans (add_le_add (mul_le_mul_right ht _) le_rfl)

/-- Necessary high-frequency concentration in deficit form. The
selected path is independent of K, and the bound holds for every K. -/
theorem highMoment_deficit (hd : 4 ≤ d) (hν : 0 < ν)
    {T : ℝ} (hT : 0 < T) {θ : ℝ≥0∞}
    (large : θ < Q (euclidean d) (wholeSq d (d-2)) ν T a) :
    ∃ p : LHPath (euclidean d) ν a,
      (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) T), θ ≤ wholeSq d (d-2) (p.1 t)) ∧
      ∀ K : ℝ, 0 ≤ K →
        (∫⁻ t in Ioo (0:ℝ) T, θ - highMoment d (d-2) (p.1 t) K) ≤
          lowBudget d ν K a := by
  obtain ⟨p,hp⟩ := path_of_large_Q (euclidean d) (wholeSq d (d-2)) large
  refine ⟨p,hp,?_⟩
  intro K hK
  calc
    _ ≤ ∫⁻ t in Ioo (0:ℝ) T, lowCost p K t := by
      apply lintegral_mono_ae
      filter_upwards [hp,critical_split_ae hd p (T:=T) hK] with t ht hs
      exact tsub_le_iff_right.mpr (ht.trans hs)
    _ ≤ _ := lowCost_budget hν p hK hT

/-- Only the measured low-gradient cost is used to locate exceptional
times; the high moment need not have an independently established
time-measurable representative. -/
theorem lowCost_bad_measure (hν : 0 < ν) (p : LHPath (euclidean d) ν a)
    {T K η : ℝ} (hT : 0 < T) (hK : 0 ≤ K) (hη : 0 < η) :
    (volume.restrict (Ioo (0:ℝ) T)) {t | ENNReal.ofReal (η/2) ≤ lowCost p K t}
      ≤ ENNReal.ofReal (K^(d-4)*‖a‖^2/(ν*η)) := by
  have hpos : 0 < η/2 := by positivity
  have h := meas_ge_le_lintegral_div (lowCost_measurable p K hT)
    (ne_of_gt (ENNReal.ofReal_pos.mpr hpos)) ENNReal.ofReal_ne_top
  calc
    _ ≤ (∫⁻ t in Ioo (0:ℝ) T, lowCost p K t) / ENNReal.ofReal (η/2) := h
    _ ≤ lowBudget d ν K a / ENNReal.ofReal (η/2) :=
      ENNReal.div_le_div_right (lowCost_budget hν p hK hT) _
    _ = _ := by
      unfold lowBudget
      rw [← ENNReal.ofReal_div_of_pos hpos]
      congr 1
      field_simp [hν.ne',hη.ne'] <;> ring

/-- The high critical moment must be at least half the threshold
outside the exceptional low-gradient times. This is an unconditional
necessary condition on the original weak path selected by Q. -/
theorem concentration_obstruction (hd : 4 ≤ d) (hν : 0 < ν)
    {T η : ℝ} (hT : 0 < T) (hη : 0 < η)
    (large : ENNReal.ofReal η < Q (euclidean d) (wholeSq d (d-2)) ν T a) :
    ∃ p : LHPath (euclidean d) ν a, ∀ K : ℝ, 0 ≤ K →
      ((volume.restrict (Ioo (0:ℝ) T)) {t | ENNReal.ofReal (η/2) ≤ lowCost p K t}
        ≤ ENNReal.ofReal (K^(d-4)*‖a‖^2/(ν*η))) ∧
      ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) T),
        lowCost p K t < ENNReal.ofReal (η/2) →
          ENNReal.ofReal (η/2) ≤ highMoment d (d-2) (p.1 t) K := by
  obtain ⟨p,hp⟩ := path_of_large_Q (euclidean d) (wholeSq d (d-2)) large
  refine ⟨p,?_⟩
  intro K hK
  refine ⟨lowCost_bad_measure hν p hT hK hη,?_⟩
  filter_upwards [hp,critical_split_ae hd p (T:=T) hK] with t ht hs
  intro hlo
  by_contra! hhi
  have hsum := ENNReal.add_lt_add hlo hhi
  have heq : ENNReal.ofReal (η/2) + ENNReal.ofReal (η/2) = ENNReal.ofReal η := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1 <;> ring
  rw [heq] at hsum
  exact (not_lt_of_ge (ht.trans hs)) hsum

/-- Quantitative three-quarter concentration: once the growing
cutoff satisfies the indicated energy inequality, the exceptional
low-gradient times have measure at most T/4. This does not claim
that such a concentration path is impossible. -/
theorem concentration_three_quarters (hd : 5 ≤ d) (hν : 0 < ν)
    {T η K : ℝ} (hT : 0 < T) (hη : 0 < η) (hK : 0 ≤ K)
    (cutoff : K^(d-4)*‖a‖^2 ≤ ν*η*T/4)
    (large : ENNReal.ofReal η < Q (euclidean d) (wholeSq d (d-2)) ν T a) :
    ∃ p : LHPath (euclidean d) ν a,
      ((volume.restrict (Ioo (0:ℝ) T)) {t | ENNReal.ofReal (η/2) ≤ lowCost p K t}
        ≤ ENNReal.ofReal (T/4)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) T),
        lowCost p K t < ENNReal.ofReal (η/2) →
          ENNReal.ofReal (η/2) ≤ highMoment d (d-2) (p.1 t) K := by
  obtain ⟨p,hp⟩ := concentration_obstruction (by omega : 4 ≤ d)
    hν hT hη large
  obtain ⟨hm,hc⟩ := hp K hK
  refine ⟨p,hm.trans (ENNReal.ofReal_le_ofReal ?_),hc⟩
  apply (div_le_iff₀ (mul_pos hν hη)).mpr
  calc
    K^(d-4)*‖a‖^2 ≤ ν*η*T/4 := cutoff
    _ = (T/4)*(ν*η) := by ring

end Physical

#check @path_of_large_Q
#check @critical_split_ae
#check @highMoment_deficit
#check @concentration_obstruction
#check @concentration_three_quarters

end
end AttackOnStokes.Bridges.QFAAdmissionSupercritical