import MMSMQuantumExclusion.Spine.Action
import MMSMQuantumExclusion.Spine.Budget
import Mathlib.Topology.MetricSpace.Basic

/-!
# BX45 for the project certificate catalogue

Joint openness links the actual finite prefixes to the compact budget
theorem. The reverse implication uses only singleton parameter sets.
-/

open MeasureTheory Set BTierLeanTreeMirror
open BTierLeanTreeMirror.QUANTUM_EXCLUSION
open scoped ENNReal

namespace MMSMQuantumExclusion

set_option autoImplicit false

universe u

variable {D : Type u} [TopologicalSpace D]

/-- Every fixed horizon and certificate index has a jointly open test. -/
def JointRegions (C : MMSM.RealViscosity → CertificateFamily D) : Prop :=
  ∀ n j, IsOpen {z : MMSM.RealViscosity × D | z.2 ∈ (C z.1).region n j}

theorem JointRegions.prefix_open {C : MMSM.RealViscosity → CertificateFamily D}
    (ho : JointRegions C) (n N : ℕ) :
    IsOpen {z : MMSM.RealViscosity × D | z.2 ∈ (C z.1).prefix n N} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  intro z hz
  obtain ⟨j, hj, hzj⟩ := hz
  have hm : z ∈ {x : MMSM.RealViscosity × D | x.2 ∈ (C x.1).region n j} := hzj
  apply Filter.mem_of_superset ((ho n j).mem_nhds hm)
  intro x hx
  exact ⟨j, hj, hx⟩

variable [MeasurableSpace D]

/-- The horizon index n denotes time n + 1 and budget N uses indices 0 through N.
The exceptional data may depend on the center of the relative viscosity ball. -/
def UniformCatalogue (μ : Measure D) (C : MMSM.RealViscosity → CertificateFamily D) : Prop :=
  ∀ (n : ℕ) (J : Set MMSM.RealViscosity), IsCompact J → ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ (N : ℕ) (η : ℝ), 0 < η ∧
      1 - ε < ⨅ ν ∈ J, μ (robustPrefix (fun k v => (C v).prefix n k) J N η ν)

variable [OpensMeasurableSpace D]

theorem JointRegions.measurable_region {C : MMSM.RealViscosity → CertificateFamily D}
    (ho : JointRegions C) (ν : MMSM.RealViscosity) (n j : ℕ) :
    MeasurableSet ((C ν).region n j) := by
  have hmap : Continuous (fun a : D => (ν, a)) := continuous_const.prodMk continuous_id
  exact ((ho n j).preimage hmap).measurableSet

theorem JointRegions.measurable_robust {C : MMSM.RealViscosity → CertificateFamily D}
    (ho : JointRegions C) (n : ℕ) (J : Set MMSM.RealViscosity) (hJ : IsCompact J)
    (N : ℕ) (η : ℝ) (ν : MMSM.RealViscosity) :
    MeasurableSet (robustPrefix (fun k v => (C v).prefix n k) J N η ν) :=
  robustPrefix_measurableSet (fun k v => (C v).prefix n k) J hJ (ho.prefix_open n) N η ν

variable (μ : Measure D) [IsProbabilityMeasure μ]
  (U : MMSM.RealViscosity → Evolution D)
  (C : MMSM.RealViscosity → CertificateFamily D)

/-- The compact budget follows from physical zero defect at each viscosity.
Calibration and soundness/completeness identify the measured horizon. -/
theorem uniform_catalogue_of_zero
    (hcal : ∀ ν, (U ν).Calibrated ν)
    (hc : ∀ ν, (C ν).SoundComplete ((U ν).action ν))
    (ho : JointRegions C)
    (hz : ∀ ν, ZeroDefect μ ((U ν).action ν)) :
    UniformCatalogue μ C := by
  intro n J hJ ε hε
  refine compact_budget_eps μ (fun k v => (C v).prefix n k) J hJ
    (fun ν => (C ν).prefix_monotone n) (ho.prefix_open n) ?_ ε hε
  intro ν _
  have hident : (C ν).horizon n = (U ν).survives n :=
    (hc ν n).trans ((U ν).finite_eq (hcal ν) n)
  have hm : MeasurableSet ((U ν).survives n) := by
    rw [← hident]
    exact (C ν).measurable_horizon (ho.measurable_region ν) n
  rw [(C ν).prefix_exhaust n, hident]
  exact (U ν).survival_full μ (hcal ν) (hz ν) n hm

/-- The singleton test already forces mass one on each catalogue horizon. -/
theorem horizon_full_of_uniform (hunif : UniformCatalogue μ C)
    (ν : MMSM.RealViscosity) (n : ℕ) : μ ((C ν).horizon n) = 1 := by
  refine le_antisymm NativeImports.Nativizer02.ProbabilityMass.prob_le_one ?_
  by_contra h
  have hlt : μ ((C ν).horizon n) < 1 := lt_of_not_ge h
  have hε : 0 < 1 - μ ((C ν).horizon n) := by
    by_contra he
    have hle : 1 ≤ 0 + μ ((C ν).horizon n) := tsub_le_iff_right.mp (le_of_not_gt he)
    rw [zero_add] at hle
    exact h hle
  obtain ⟨N, η, hη, hmass⟩ := hunif n {ν} isCompact_singleton
    (1 - μ ((C ν).horizon n)) hε
  rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top hlt.le] at hmass
  let A := robustPrefix (fun k v => (C v).prefix n k) {ν} N η ν
  have hpoint : μ ((C ν).horizon n) < μ A :=
    lt_of_lt_of_le hmass (iInf_le_of_le ν (iInf_le_of_le (Set.mem_singleton ν) le_rfl))
  have hsub : A ⊆ (C ν).horizon n := by
    intro a ha
    exact (C ν).prefix_subset_horizon n N
      (ha ν (Set.mem_singleton ν) (by rw [dist_self]; exact hη.le))
  exact (not_lt_of_ge (measure_mono hsub)) hpoint

/-- At a fixed law the uniform catalogue statement and pointwise zero defect
are equivalent under the physical identifications and joint openness. -/
theorem zero_iff_uniform_catalogue
    (hcal : ∀ ν, (U ν).Calibrated ν)
    (hc : ∀ ν, (C ν).SoundComplete ((U ν).action ν))
    (ho : JointRegions C) :
    (∀ ν, ZeroDefect μ ((U ν).action ν)) ↔ UniformCatalogue μ C := by
  refine ⟨uniform_catalogue_of_zero μ U C hcal hc ho, ?_⟩
  intro hunif ν
  apply ((U ν).zero_iff_survival μ (hcal ν)).mpr
  intro n
  have hident : (C ν).horizon n = (U ν).survives n :=
    (hc ν n).trans ((U ν).finite_eq (hcal ν) n)
  rw [← hident]
  exact (NativeImports.Nativizer02.ProbabilityMass.prob_compl_eq_zero_iff
    ((C ν).measurable_horizon (ho.measurable_region ν) n)).mpr
      (horizon_full_of_uniform μ C hunif ν n)

end MMSMQuantumExclusion
