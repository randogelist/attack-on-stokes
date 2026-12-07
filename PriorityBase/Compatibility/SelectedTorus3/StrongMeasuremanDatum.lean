import StrongMeasuremanAction
import MeasuremanPeriodicData
import MethbokeAddon.EhrenfestObstruction.Definitions
import SingularClosure.CriticalCubeL2

/-! The smooth periodic data code stores a continuous torus field and the
derivatives of its Euclidean lift. Its native three-dimensional datum has
exactly this physical field. -/

set_option autoImplicit false
open Set MeasureTheory ModifiedNSE SingularClosure
open MethbokeAddon.EhrenfestObstruction
open scoped ContDiff

namespace StrongMeasureman

private theorem quotientPoint_add_unitVector (x : Vec) (i : Fin 3) :
    Periodic.quotientPoint (x + unitVector i) = Periodic.quotientPoint x := by
  funext j
  by_cases h : i = j
  · subst j
    simp [Periodic.quotientPoint, unitVector, PiLp.add_apply]
  · simp [Periodic.quotientPoint, unitVector, PiLp.add_apply, Ne.symm h]

private theorem code_smoothSigmaZero (z : Measureman.periodicSmoothData 3) :
    SmoothSigmaZero (fun x => z.val.1 (Periodic.quotientPoint x)) := by
  obtain ⟨hj, he, _, hd⟩ := z.property
  have ha := Measureman.admissible_of_periodicSmoothData z
  refine ⟨ha.1, fun x i => congrArg z.val.1 (quotientPoint_add_unitVector x i), ?_, ?_⟩
  · intro x
    rw [show (fun y => z.val.1 (Periodic.quotientPoint y)) = z.val.2.1 from (funext he).symm]
    have hjet := hj.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := 1)
      (WithTop.coe_le_coe.mpr le_top) uniqueDiffOn_univ (Set.mem_univ x)
    have hdiv := hd x
    simpa only [hjet, iteratedFDerivWithin_univ, iteratedFDeriv_one_apply,
      divergence, coordinateDerivative, unitVector] using hdiv
  · have hm := criticalCubeTorusMap_measurePreserving
    refine ⟨ha.1.continuous.continuousOn.integrableOn_compact isCompact_unitCube, ?_⟩
    change (∫ x, z.val.1 (criticalCubeTorusMap x) ∂volume.restrict unitCube) = 0
    rw [← integral_map hm.measurable.aemeasurable (z.val.1.continuous.aestronglyMeasurable),
      hm.map_eq]
    change (∫ y, z.val.1 y ∂Measure.pi (fun _ : Fin 3 => AddCircle.haarAddCircle)) = 0
    have hc : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
      simpa using AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))
    rw [← hc]
    exact ha.2.2

/-- The native smooth datum is the original torus field lifted periodically to space. -/
noncomputable def periodicCodeDatum (z : Measureman.periodicSmoothData 3) : SmoothDatum :=
  ⟨fun x => z.val.1 (Periodic.quotientPoint x), code_smoothSigmaZero z⟩

@[simp] theorem periodicCodeDatum_apply (z : Measureman.periodicSmoothData 3) (x : Vec) :
    (periodicCodeDatum z).val x = z.val.1 (Periodic.quotientPoint x) := rfl

private def spaceToTorus : C(Vec, Periodic.Torus 3) where
  toFun := Periodic.quotientPoint
  continuous_toFun := by
    unfold Periodic.quotientPoint
    fun_prop

/-- The pullback to the fundamental cube varies continuously in the space of
continuous fields, before passing to integrals or Fourier coefficients. -/
noncomputable def periodicCodeDatumOnCube
    (z : Measureman.periodicSmoothData 3) : C(↥unitCube, Vec) :=
  z.val.1.comp (spaceToTorus.comp ⟨Subtype.val, continuous_subtype_val⟩)

@[simp] theorem periodicCodeDatumOnCube_apply (z : Measureman.periodicSmoothData 3)
    (x : unitCube) : periodicCodeDatumOnCube z x = (periodicCodeDatum z).val x := rfl

theorem continuous_periodicCodeDatumOnCube : Continuous periodicCodeDatumOnCube :=
  (ContinuousMap.continuous_precomp _).comp (continuous_fst.comp continuous_subtype_val)

theorem continuous_periodicCodeDatum_joint :
    Continuous (fun p : (Measureman.periodicSmoothData 3) × Vec =>
      (periodicCodeDatum p.1).val p.2) :=
  (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).eval
    (spaceToTorus.continuous.comp continuous_snd)

theorem continuous_periodicCodeDatum_eval (x : Vec) :
    Continuous (fun z : Measureman.periodicSmoothData 3 => (periodicCodeDatum z).val x) :=
  (continuous_fst.comp continuous_subtype_val).eval continuous_const

theorem measurable_periodicCodeDatum_eval (x : Vec) :
    @Measurable (Measureman.periodicSmoothData 3) Vec (borel _) _
      (fun z => (periodicCodeDatum z).val x) := by
  borelize ↥(Measureman.periodicSmoothData 3)
  exact (continuous_periodicCodeDatum_eval x).measurable

/-- A measurable sample of the original smooth code gives measurable physical
evaluations on that same sample space. -/
theorem measurable_sample_periodicCodeDatum_eval {Ω : Type*} [MeasurableSpace Ω]
    (code : Ω → Measureman.periodicSmoothData 3)
    (hcode : @Measurable Ω _ _ (borel _) code) (x : Vec) :
    Measurable (fun sample => (periodicCodeDatum (code sample)).val x) :=
  (measurable_periodicCodeDatum_eval x).comp hcode

/-- Each native cutoff action at its own QFB waiting time is Borel on the
original smooth periodic code, for every fixed law on this carrier. -/
theorem measurable_periodicCodeBudgetAction (ν : ℝ) (hν : 0 < ν) (n : ℕ) :
    @Measurable (Measureman.periodicSmoothData 3) _ (borel _) _
      (torusBudgetAction ν hν n ∘ periodicCodeDatum) := by
  borelize ↥(Measureman.periodicSmoothData 3)
  exact measurable_torusBudgetAction ν hν periodicCodeDatum measurable_periodicCodeDatum_eval n

/-- The same action is measurable on the original sampling space whenever
the periodic smooth code is sampled measurably. -/
theorem measurable_sample_periodicCodeBudgetAction {Ω : Type*} [MeasurableSpace Ω]
    (code : Ω → Measureman.periodicSmoothData 3)
    (hcode : @Measurable Ω _ _ (borel _) code) (ν : ℝ) (hν : 0 < ν) (n : ℕ) :
    Measurable (torusBudgetAction ν hν n ∘ periodicCodeDatum ∘ code) :=
  (measurable_periodicCodeBudgetAction ν hν n).comp hcode

open scoped ENNReal

/-- The countable supremum of the native cutoff actions is Borel on the original code. -/
theorem measurable_periodicCodeSupBudget (ν : ℝ) (hν : 0 < ν) :
    @Measurable (Measureman.periodicSmoothData 3) ℝ≥0∞ (borel _) _
      (fun z => ⨆ n, torusBudgetAction ν hν n (periodicCodeDatum z)) := by
  borelize ↥(Measureman.periodicSmoothData 3)
  exact Measurable.iSup (measurable_periodicCodeBudgetAction ν hν)

/-- A finite budget threshold selects a Borel set of the original smooth fields. -/
theorem measurableSet_periodicCodeBudgetSection (ν : ℝ) (hν : 0 < ν) (M : ℕ) :
    @MeasurableSet (Measureman.periodicSmoothData 3) (borel _)
      {z | (⨆ n, torusBudgetAction ν hν n (periodicCodeDatum z)) ≤ (M : ℝ≥0∞)} := by
  borelize ↥(Measureman.periodicSmoothData 3)
  exact measurableSet_le (measurable_periodicCodeSupBudget ν hν) measurable_const

/-- Pullback of the supremum along the original sample-to-code map. -/
theorem measurable_sample_periodicCodeSupBudget {Ω : Type*} [MeasurableSpace Ω]
    (code : Ω → Measureman.periodicSmoothData 3)
    (hcode : @Measurable Ω _ _ (borel _) code) (ν : ℝ) (hν : 0 < ν) :
    Measurable (fun s => ⨆ n, torusBudgetAction ν hν n (periodicCodeDatum (code s))) :=
  (measurable_periodicCodeSupBudget ν hν).comp hcode

/-- The original samples satisfying a finite budget threshold form a measurable event. -/
theorem measurableSet_sample_periodicCodeBudgetSection {Ω : Type*} [MeasurableSpace Ω]
    (code : Ω → Measureman.periodicSmoothData 3)
    (hcode : @Measurable Ω _ _ (borel _) code) (ν : ℝ) (hν : 0 < ν) (M : ℕ) :
    MeasurableSet {s | (⨆ n, torusBudgetAction ν hν n (periodicCodeDatum (code s))) ≤
      (M : ℝ≥0∞)} :=
  hcode (measurableSet_periodicCodeBudgetSection ν hν M)

#print axioms measurable_periodicCodeSupBudget
#print axioms measurableSet_periodicCodeBudgetSection
#print axioms measurable_sample_periodicCodeSupBudget
#print axioms measurableSet_sample_periodicCodeBudgetSection

end StrongMeasureman
