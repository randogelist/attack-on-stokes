import MMSMPhysical.CXCore.Spine.Atlas
import MMSMPhysical.CXCore.Spine.Gaussian
import MMSMPhysical.CXCore.Spine.Mild

/-!
MMSM with the original CX_quantum_exclusion as the sole probabilistic
conjecture. This file connects deterministic LOCAL input data to the
r3 physical selection. It does not construct the Fourier and Sobolev
objects for all dimensions. The local arguments remain visible.
-/

noncomputable section
open BTierLeanTreeMirror MMSMQuantumExclusion MeasureTheory
open BTierLeanTreeMirror.QUANTUM_EXCLUSION
set_option autoImplicit false

namespace MMSMPhysical.CXCore

abbrev Solvers (w : Windows) := ∀ i ν, Mild (flows w i ν)
abbrev Slabs (w : Windows) := ∀ i ν, Atlas (flows w i ν)

def family (w : Windows) (m : Solvers w) (b : Slabs w) : GraphFamily (flows w) :=
  fun i ν => (b i ν).graphs (m i ν).restart

/-- The action domain is identified BEFORE applying CX or selecting a model. -/
theorem action_domain (w : Windows) (m : Solvers w) (i : MMSM.Case)
    (ν : MMSM.RealViscosity) :
    regularityDomain ((profile (flows w) i ν).action ν) = Regular i ν :=
  ((flows w i ν).evolution.identify
    (restart_calibrated (flows w i ν) (m i ν).restart)).trans (flows w i ν).regular_eq.symm

/-- The exceptional set is independent of the choice of compatible windows.
This statement concerns equality of events, not equality of off-window functions. -/
theorem same_exception (w z : Windows) (m : Solvers w) (k : Solvers z)
    (i : MMSM.Case) (ν : MMSM.RealViscosity) :
    badSet ((profile (flows w) i ν).action ν) = badSet ((profile (flows z) i ν).action ν) := by
  change (regularityDomain ((profile (flows w) i ν).action ν))ᶜ =
    (regularityDomain ((profile (flows z) i ν).action ν))ᶜ
  rw [action_domain w m, action_domain z k]

/-- Selection, measurability, regularity and action identification are independent of CX. -/
theorem deterministic (w : Windows) (m : Solvers w) (b : Slabs w)
    (i : MMSM.Case) (ν : MMSM.RealViscosity) :
    MeasurableSet (selection (family w m b) i ν).admitted ∧
    (selection (family w m b) i ν).admitted = Regular i ν ∧
    Regular i ν = regularityDomain ((profile (flows w) i ν).action ν) ∧
    Regular i ν \ (selection (family w m b) i ν).admitted = ∅ :=
  ⟨(family w m b i ν).measurable_admitted, (family w m b i ν).image,
    (action_domain w m i ν).symm, (family w m b i ν).empty_gap⟩

/-- Equality of measures before the zero-defect hypothesis is used. -/
theorem excluded_measure (L : Laws) (w : Windows) (m : Solvers w) (b : Slabs w)
    (i : MMSM.Case) (ν : MMSM.RealViscosity) :
    exclusionMeasure (law L i) ((profile (flows w) i ν).action ν) =
      (law L i).restrict (selection (family w m b) i ν).admittedᶜ := by
  change (law L i).restrict (regularityDomain ((profile (flows w) i ν).action ν))ᶜ = _
  rw [action_domain w m, (deterministic w m b i ν).2.1]

/-- Same selected readout, for every fixed law, with no countability requirement on ν. -/
theorem iff_cx (L : Laws) (w : Windows) (m : Solvers w) (b : Slabs w) :
    MMSM.MMSM Data (law L) (selection (family w m b)) ↔
      CX_quantum_exclusion Data (law L) (profile (flows w)) :=
  (MMSMQuantumExclusion.native_iff Data (law L) (profile (flows w))
    (fun i ν => (family w m b i ν).charts) (selection (family w m b))
    (fun i ν => (family w m b i ν).native)
    (fun i ν => (family w m b i ν).transfer)
    (fun i ν => restart_calibrated (flows w i ν) (m i ν).restart)
    (fun i ν => (family w m b i ν).measurable_survival)).symm

/-- The fixed sampler has no viscosity or horizon argument. No growth
structure, global representation hypothesis, or coverage premise other than
the project's original zero-defect conjecture is used. -/
theorem of_sampler (s : Sampler) (w : Windows) (m : Solvers w) (b : Slabs w)
    (cx : CX_quantum_exclusion Data (law (laws s)) (profile (flows w))) :
    MMSM.MMSM Data (law (laws s)) (selection (family w m b)) :=
  (iff_cx (laws s) w m b).mpr cx

/-- The null set is computed against the initial fixed Gaussian. -/
theorem null_compl (L : Laws) (w : Windows) (m : Solvers w) (b : Slabs w)
    (cx : CX_quantum_exclusion Data (law L) (profile (flows w)))
    (i : MMSM.Case) (ν : MMSM.RealViscosity) :
    law L i (selection (family w m b) i ν).admittedᶜ = 0 := by
  have hz := cx i ν
  change law L i (regularityDomain ((profile (flows w) i ν).action ν))ᶜ = 0 at hz
  rw [action_domain w m] at hz
  rw [(deterministic w m b i ν).2.1]
  exact hz

theorem dense_frontier (L : Laws) (w : Windows) (m : Solvers w) (b : Slabs w)
    (cx : CX_quantum_exclusion Data (law L) (profile (flows w)))
    (i : MMSM.Case) (ν : MMSM.RealViscosity) :
    Dense (selection (family w m b) i ν).admitted :=
  (L i).dense_of_null_compl (null_compl L w m b cx i ν)

/-- A prescribed sequence can share a conull set. No intersection over
the entire positive real axis is used. -/
theorem countable_viscosities (L : Laws) (w : Windows) (m : Solvers w) (b : Slabs w)
    (cx : CX_quantum_exclusion Data (law L) (profile (flows w)))
    (i : MMSM.Case) (v : ℕ → MMSM.RealViscosity) :
    law L i (⋂ n, (selection (family w m b) i (v n)).admitted)ᶜ = 0 := by
  rw [Set.compl_iInter]
  exact measure_iUnion_null (fun n => null_compl L w m b cx i (v n))

/-- An externally prescribed law must be the same pushforward. -/
theorem prescribed (s : Sampler) (w : Windows) (m : Solvers w) (b : Slabs w)
    (μ : ∀ i : MMSM.Case, Measure (Data i))
    (hμ : ∀ i, μ i = (noise (s.Index i)).map (s.sample i))
    (cx : CX_quantum_exclusion Data μ (profile (flows w))) :
    MMSM.MMSM Data μ (selection (family w m b)) := by
  have he : μ = law (laws s) := funext fun i => (hμ i).trans (law_eq s i).symm
  rw [he] at cx ⊢
  exact of_sampler s w m b cx

end MMSMPhysical.CXCore
end
