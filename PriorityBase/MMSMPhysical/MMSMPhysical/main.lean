import MMSMPhysical.Spine.Prefix

/-!
# MM35. The physical MMSM frontier under CX_quantum_exclusion

L fixes the centered full-support laws on the two native families.
F supplies maximal ModifiedNSE fronts. G supplies the finite Stokes
coordinates and the two local calibration implications. The input e
is differential energy control with local restart. No hypothesis asserts
a global witness or a null representation gap.

This is conditional source. The quantified providers and the physical
zero-defect premise are not constructed by the endpoint theorem.
-/

noncomputable section
open MeasureTheory BTierLeanTreeMirror MMSMQuantumExclusion
open BTierLeanTreeMirror.QUANTUM_EXCLUSION
set_option autoImplicit false

namespace MMSMPhysical

variable (L : Laws) (F : Flows) (G : GraphFamily F)

/-- Exact equality of physical action failure and failure of the specific
selected trace image, measured by restriction of the original law. -/
theorem excluded_measure (e : Estimates F) (i : MMSM.Case) (ν : MMSM.RealViscosity) :
    exclusionMeasure (law L i) ((profile F i ν).action ν) =
      (law L i).restrict (selection G i ν).admittedᶜ :=
  (G i ν).exclusion_eq (L i) (e i ν)

/-- MM35 with the original right-hand side and the conjecture visible. -/
theorem main (e : Estimates F)
    (cx : CX_quantum_exclusion Data (law L) (profile F)) :
    MMSM.MMSM Data (law L) (selection G) :=
  MMSM.MMSM_of_quantum_exclusion Data (law L) (selection G)
    (fun i ν => (profile F i ν).action ν)
    (fun i ν => (G i ν).native)
    (fun i ν => (G i ν).measurable_admitted)
    (fun i ν => (F i ν).action_identifies (e i ν))
    cx
    (fun i ν => by
      change law L i ((G i ν).model.regular \ (G i ν).model.admitted) = 0
      rw [(G i ν).empty_gap, measure_empty])

/-- An independent route via the one-way transfer in PreLean r1. -/
theorem iff_cx (e : Estimates F) :
    MMSM.MMSM Data (law L) (selection G) ↔
      CX_quantum_exclusion Data (law L) (profile F) :=
  (MMSMQuantumExclusion.native_iff Data (law L) (profile F)
    (fun i ν => (G i ν).charts) (selection G)
    (fun i ν => (G i ν).native)
    (fun i ν => (G i ν).transfer)
    (fun i ν => ((F i ν).continuation (e i ν)).calibrated)
    (fun i ν => (G i ν).measurable_survival)).symm

/-- Each failure event can depend on viscosity. No common conull
intersection over all positive real viscosities is taken. -/
theorem iff_window_null :
    MMSM.MMSM Data (law L) (selection G) ↔
      ∀ i ν n, law L i ((profile F i ν).survives n)ᶜ = 0 :=
  forall_congr' fun i => forall_congr' fun ν => (G i ν).all_windows (L i)

/-- The finite Gaussian test is an alternative sufficient input. It is
an open estimate, and is not assumed by main. -/
theorem of_emporer (h : Exhausts L) :
    MMSM.MMSM Data (law L) (selection G) :=
  (iff_window_null L F G).mpr (windows_of_exhaustion L F h)

/-- Dimension two is discharged only if the stated physical theorem is supplied. -/
theorem of_ge_three (e : Estimates F)
    (two : ∀ i : MMSM.Case, i.1.val = 2 → ∀ ν, Regular i ν = Set.univ)
    (higher : ∀ i : MMSM.Case, 3 ≤ i.1.val → ∀ ν,
      ZeroDefect (law L i) ((profile F i ν).action ν)) :
    MMSM.MMSM Data (law L) (selection G) := by
  apply main L F G e
  intro i ν
  rcases i.1.property.eq_or_lt with he | hl
  · change law L i (badSet ((F i ν).evolution.action ν)) = 0
    rw [failure_eq (F i ν) (e i ν), two i he.symm ν, Set.compl_univ, measure_empty]
  · exact higher i hl ν

/-- Every nonempty open neighborhood meets the selected image under CX. -/
theorem dense_frontier (e : Estimates F)
    (cx : CX_quantum_exclusion Data (law L) (profile F))
    (i : MMSM.Case) (ν : MMSM.RealViscosity) : Dense (selection G i ν).admitted :=
  (G i ν).dense_admitted (L i) (e i ν) (cx i ν)

/-- Use an externally prescribed law only with a proof of equality to the
sampler law. The same rewrite acts on both the action and the target. -/
theorem of_prescribed (e : Estimates F)
    (Ω : MMSM.Case → Type) [∀ i, MeasurableSpace (Ω i)]
    (P : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    (heads : ∀ i, FixedLaw.Heads (P i) (Data i))
    (μ : ∀ i, Measure (Data i))
    (hμ : ∀ i, μ i = (P i).map (heads i).sample)
    (cx : CX_quantum_exclusion Data μ (profile F)) :
    MMSM.MMSM Data μ (selection G) := by
  have he : μ = law (lawsOfHeads Ω P heads) := funext hμ
  rw [he] at cx ⊢
  exact main (lawsOfHeads Ω P heads) F G e cx

end MMSMPhysical
end
