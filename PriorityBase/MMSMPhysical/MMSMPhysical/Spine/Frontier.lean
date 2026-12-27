import MMSMPhysical.Spine.Law
import MMSMPhysical.Spine.Selection

/-! MM23, MM29, MM30 and MM34 on the actual native predicate.
Only the fixed law has a probability argument. A choice of maximal flow
has no power to change the exceptional set once it has been calibrated. -/

noncomputable section
open MeasureTheory BTierLeanTreeMirror MMSMQuantumExclusion
open BTierLeanTreeMirror.QUANTUM_EXCLUSION
open scoped ENNReal
set_option autoImplicit false

namespace MMSMPhysical

variable {i : MMSM.Case} {ν : MMSM.RealViscosity} {F : Flow i ν}

theorem failure_eq (F : Flow i ν) (g : Growth F.evolution ν) :
    badSet (F.evolution.action ν) = (Regular i ν)ᶜ := by
  change (regularityDomain (F.evolution.action ν))ᶜ = _
  rw [F.action_identifies g]

theorem same_failure (F₁ F₂ : Flow i ν)
    (g₁ : Growth F₁.evolution ν) (g₂ : Growth F₂.evolution ν) :
    badSet (F₁.evolution.action ν) = badSet (F₂.evolution.action ν) :=
  (failure_eq F₁ g₁).trans (failure_eq F₂ g₂).symm

namespace Graphs

variable (G : Graphs F)

theorem exclusion_eq (L : FixedLaw (Data i)) (g : Growth F.evolution ν) :
    exclusionMeasure L.μ (F.evolution.action ν) = L.μ.restrict G.model.admittedᶜ := by
  change L.μ.restrict (badSet (F.evolution.action ν)) = _
  rw [failure_eq F g, G.image]

theorem cell_iff (L : FixedLaw (Data i)) (g : Growth F.evolution ν) :
    ZeroDefect L.μ (F.evolution.action ν) ↔ MMSM.FrontierAt L.μ G.model := by
  letI : IsProbabilityMeasure L.μ := L.prob
  have he := frontier_iff_quantum_exclusion_and_null_gap L.μ G.model
    (F.evolution.action ν) (F.action_identifies g) G.measurable_admitted G.native.soundness
  constructor
  · intro hz
    exact he.mpr ⟨hz, by rw [G.empty_gap, measure_empty]⟩
  · intro hf
    exact (he.mp hf).1

theorem dense_admitted (L : FixedLaw (Data i)) (g : Growth F.evolution ν)
    (hz : ZeroDefect L.μ (F.evolution.action ν)) : Dense G.model.admitted := by
  apply L.dense_of_null_compl
  rw [G.image, ← failure_eq F g]
  exact hz

/-- Direct window route. Neither energy growth nor action identification
is used to pass from countably many full-mass windows to full mass. -/
theorem all_windows (L : FixedLaw (Data i)) :
    MMSM.FrontierAt L.μ G.model ↔ ∀ n, L.μ (F.evolution.survives n)ᶜ = 0 := by
  letI : IsProbabilityMeasure L.μ := L.prob
  have hA : G.model.admitted = ⋂ n, F.evolution.survives n := by
    rw [G.image, F.regular_eq]
    ext a
    rw [F.evolution.regular_iff_windows, Set.mem_iInter]
  have hm := NativeImports.Nativizer02.ProbabilityMass.prob_compl_eq_zero_iff
    (μ := L.μ) G.measurable_admitted
  have he : L.μ G.model.admittedᶜ = 0 ↔ ∀ n, L.μ (F.evolution.survives n)ᶜ = 0 := by
    rw [hA, Set.compl_iInter]
    exact NativeImports.Nativizer02.OuterNullCore.outerMeasure_iUnion_null_iff L.μ.toOuterMeasure
  exact ⟨fun h => he.mp (hm.mpr h.2.2),
    fun h => ⟨G.measurable_admitted, G.native.soundness, hm.mp (he.mpr h)⟩⟩

end Graphs

/-- The measure is indexed only by the registered case, before viscosity. -/
abbrev Laws := ∀ i : MMSM.Case, FixedLaw (Data i)
abbrev Flows := ∀ i : MMSM.Case, ∀ ν : MMSM.RealViscosity, Flow i ν
abbrev GraphFamily (F : Flows) := ∀ i ν, Graphs (F i ν)
abbrev Estimates (F : Flows) := ∀ i ν, Growth (F i ν).evolution ν

def law (L : Laws) (i : MMSM.Case) : Measure (Data i) := (L i).μ

instance law_probability (L : Laws) (i : MMSM.Case) : IsProbabilityMeasure (law L i) :=
  (L i).prob

def profile (F : Flows) (i : MMSM.Case) (ν : MMSM.RealViscosity) :
    Evolution (Data i) := (F i ν).evolution

def selection {F : Flows} (G : GraphFamily F) (i : MMSM.Case) (ν : MMSM.RealViscosity) :
    MMSM.Model.{0,0} (Data i) := (G i ν).model

/-- A direct sampler interface, when the linear-topological and
finite-projection inputs of MM03 are available. -/
def lawsOfHeads
    (Ω : MMSM.Case → Type) [∀ i, MeasurableSpace (Ω i)]
    (P : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    (heads : ∀ i, FixedLaw.Heads (P i) (Data i)) : Laws :=
  fun i => FixedLaw.ofHeads (heads i)

end MMSMPhysical
end
