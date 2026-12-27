import MMSMQuantumExclusion.Spine.Catalogue
import MMSMQuantumExclusion.Spine.Frontier
import MMSMQuantumExclusion.Spine.Mixture
import MMSMQuantumExclusion.Spine.Tests
import MMSMQuantumExclusion.Spine.Uniform

/-!
# MMSM on the exhaustive physical selection

BX42–BX45. The measure depends on the case only. The physical inputs are
finite-window chart data, the continuation criterion and measurability.
The main equivalence makes no assumption on a global representation gap.
-/

open MeasureTheory BTierLeanTreeMirror
open BTierLeanTreeMirror.QUANTUM_EXCLUSION
open scoped ENNReal
set_option autoImplicit false

namespace MMSMQuantumExclusion

universe u v w

variable (D : MMSM.Case → Type u) [∀ i, MeasurableSpace (D i)]
  (μ : ∀ i, Measure (D i)) [∀ i, IsProbabilityMeasure (μ i)]
  (U : ∀ i, MMSM.RealViscosity → Evolution (D i))
  (C : ∀ i ν, Charts.{u,v,w} (U i ν))

/-- Equation (96) on the model obtained from compatible finite charts. -/
theorem main (h : ∀ i ν, (U i ν).Calibrated ν)
    (hm : ∀ i ν n, MeasurableSet ((U i ν).survives n)) :
    CX_quantum_exclusion D μ U ↔ MMSM.MMSM D μ (fun i ν => (C i ν).model) := by
  constructor
  · intro hz i ν
    exact ((C i ν).cell_iff (μ i) (h i ν) (hm i ν)).mp (hz i ν)
  · intro hf i ν
    exact ((C i ν).cell_iff (μ i) (h i ν) (hm i ν)).mpr (hf i ν)

/-- Forward endpoint with MM29 visible as a theorem argument. -/
theorem of_cx (h : ∀ i ν, (U i ν).Calibrated ν)
    (hm : ∀ i ν n, MeasurableSet ((U i ν).survives n))
    (cx : CX_quantum_exclusion D μ U) :
    MMSM.MMSM D μ (fun i ν => (C i ν).model) :=
  (main D μ U C h hm).mp cx

/-- If two-dimensional global existence is supplied deterministically,
only dimensions at least three need a zero-defect hypothesis. -/
theorem of_cx_ge_three (h : ∀ i ν, (U i ν).Calibrated ν)
    (hm : ∀ i ν n, MeasurableSet ((U i ν).survives n))
    (h₂ : ∀ i : MMSM.Case, i.1.val = 2 → ∀ ν a, (U i ν).lifetime a = ∞)
    (h₃ : ∀ i : MMSM.Case, 3 ≤ i.1.val → ∀ ν, ZeroDefect (μ i) ((U i ν).action ν)) :
    MMSM.MMSM D μ (fun i ν => (C i ν).model) := by
  apply of_cx D μ U C h hm
  intro i ν
  rcases i.1.property.eq_or_lt with he | hl
  · have hu : (U i ν).regular = Set.univ := Set.eq_univ_of_forall (h₂ i he.symm ν)
    change (μ i) (regularityDomain ((U i ν).action ν))ᶜ = 0
    rw [(U i ν).identify (h i ν), hu, Set.compl_univ, measure_empty]
  · exact h₃ i hl ν

variable [∀ i, TopologicalSpace (D i)] [∀ i, OpensMeasurableSpace (D i)]

/-- Equations (96) and (102) use the same fixed laws. The certificate
assumptions supply measurability for the frontier in this formulation. -/
theorem frontier_iff_catalogue
    (F : ∀ i, MMSM.RealViscosity → CertificateFamily (D i))
    (h : ∀ i ν, (U i ν).Calibrated ν)
    (hc : ∀ i ν, (F i ν).SoundComplete ((U i ν).action ν))
    (ho : ∀ i, JointRegions (F i)) :
    MMSM.MMSM D μ (fun i ν => (C i ν).model) ↔ ∀ i, UniformCatalogue (μ i) (F i) := by
  have hm : ∀ i ν n, MeasurableSet ((U i ν).survives n) := by
    intro i ν n
    rw [← (U i ν).finite_eq (h i ν) n, ← hc i ν n]
    exact (F i ν).measurable_horizon ((ho i).measurable_region ν) n
  refine (main D μ U C h hm).symm.trans ?_
  exact forall_congr' fun i =>
    zero_iff_uniform_catalogue (μ i) (U i) (F i) (h i) (hc i) (ho i)

/-- The selected witnesses, horizon measurability and gap are all derived
when starting with an actual countable catalogue and local decoder. -/
theorem catalogue_main
    (F : ∀ i, MMSM.RealViscosity → CertificateFamily (D i))
    (h : ∀ i ν, (U i ν).Calibrated ν)
    (hc : ∀ i ν, (F i ν).SoundComplete ((U i ν).action ν))
    (ho : ∀ i, JointRegions (F i))
    (B : ∀ i ν, Decoder.{u,w} (F i ν)) :
    CX_quantum_exclusion D μ U ↔
      MMSM.MMSM D μ (fun i ν =>
        (fromCatalogue (F i ν) (h i ν) (hc i ν) (B i ν)).model) := by
  refine main D μ U
    (fun i ν => fromCatalogue (F i ν) (h i ν) (hc i ν) (B i ν)) h ?_
  intro i ν n
  rw [← horizon_eq (F i ν) n (h i ν) (hc i ν)]
  exact (F i ν).measurable_horizon ((ho i).measurable_region ν) n

end MMSMQuantumExclusion
