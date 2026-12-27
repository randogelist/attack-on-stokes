import MMSMGaussianFinal.Spine.Cell
import Mathlib.MeasureTheory.OuterMeasure.Basic

/-! Separate missing finite witnesses from failure to realize the same trace globally. -/
open MeasureTheory Set
open BTierLeanTreeMirror
open BTierLeanTreeMirror.QUANTUM_EXCLUSION
set_option autoImplicit false

namespace MMSMGaussianFinal

universe u v w
variable {E : Type u} [MeasurableSpace E]
variable (μ : Measure E) (M : MMSM.Model.{u,v} E)
  (A : ActionProfile E) (W : MMSM.Windows.{u,w} E)

/-- A different null exceptional set is allowed for each horizon. -/
def WindowGaps : Prop :=
  (∀ n, μ (finiteRegularity A n \ W.admitted n) = 0) ∧
  μ (W.allAdmitted \ M.admitted) = 0

/-- Sufficiency uses only the countable union of the finite omissions
and the additional global realization gap. -/
theorem gap_of_windows (identify : regularityDomain A = M.regular)
    (g : WindowGaps μ M A W) :
    μ (M.regular \ M.admitted) = 0 := by
  let missing := fun n => finiteRegularity A n \ W.admitted n
  have hw : μ (⋃ n, missing n) = 0 := measure_iUnion_null_iff.mpr g.1
  refine measure_mono_null ?_ (measure_union_null hw g.2)
  intro x hx
  by_cases h : x ∈ ⋃ n, missing n
  · exact Or.inl h
  · refine Or.inr ⟨(W.mem_allAdmitted_iff x).mpr ?_, hx.2⟩
    intro n
    have hr : x ∈ regularityDomain A := by
      rw [identify]
      exact hx.1
    by_contra hn
    have hmiss : x ∈ missing n :=
      ⟨regularityDomain_subset_finiteRegularity A n hr, hn⟩
    exact h (Set.mem_iUnion.mpr ⟨n, hmiss⟩)

/-- The converse uses the trace-preserving restriction of selected witnesses. -/
theorem windows_of_frontier [IsProbabilityMeasure μ]
    (restricts : M.admitted ⊆ W.allAdmitted)
    (h : MMSM.FrontierAt μ M) : WindowGaps μ M A W := by
  have hc : μ M.admittedᶜ = 0 :=
    (NativeImports.Nativizer02.ProbabilityMass.prob_compl_eq_zero_iff h.1).2 h.2.2
  constructor
  · intro n
    refine measure_mono_null ?_ hc
    intro x hx
    change x ∉ M.admitted
    intro ha
    exact hx.2 ((W.mem_allAdmitted_iff x).mp (restricts ha) n)
  · refine measure_mono_null ?_ hc
    exact fun _ hx => hx.2

theorem cell_iff_windows [IsProbabilityMeasure μ] [AddCommGroup E] [Module ℝ E]
    (identify : regularityDomain A = M.regular)
    (meas : MeasurableSet M.admitted)
    (sound : M.admitted ⊆ M.regular)
    (p : ∀ n, Inputs μ (finiteRegularity A n))
    (restricts : M.admitted ⊆ W.allAdmitted) :
    MMSM.FrontierAt μ M ↔ RotationTest μ A ∧ WindowGaps μ M A W := by
  have e := cell_iff μ A M identify meas sound p
  constructor
  · intro h
    exact ⟨(e.mp h).1, windows_of_frontier μ M A W restricts h⟩
  · rintro ⟨ht, hw⟩
    exact e.mpr ⟨ht, gap_of_windows μ M A W identify hw⟩

end MMSMGaussianFinal
