import ModifiedNSE.MonsterTheorem
import ModifiedNSE.Boxes

/-! Datumwise viscosity transfer for the native three-dimensional contracts. -/

set_option autoImplicit false

namespace ModifiedNSE.NativeBoxes

open SingularClosure MethbokeAddon MethbokeAddon.NSEABReduction MethbokeAddon.WeakFouriermanB
open scoped ENNReal

abbrev PositiveViscosity := {ν : ℝ // 0 < ν}

def WholeRegular (ν : ℝ) (a : R3Ehrenfest.SmoothDatum) : Prop :=
  ∃ (u : Velocity) (p : Pressure), R3Ehrenfest.GlobalSmoothNSE ν a u p

/-- The native obstruction transfer and the proved periodic regularity class
reduce A to the periodic data outside that class, at this same viscosity. -/
theorem nseA_iff_outside_fourierClass (ν : ℝ) (hν : 0 < ν)
    (transfer : WholeSpaceObstruction ν ↔ PeriodicObstruction ν) :
    R3Ehrenfest.NSE_A ν ↔
      ∀ b : Field, SmoothSigmaZero b → b ∉ NativeCoverage.fourierClass ν hν →
        Native.Regular3 ν b := by
  apply ((equivalence_iff_obstruction_transfer ν hν).mpr transfer).trans
  constructor
  · intro allB b hb _
    exact allB b hb
  · intro outside b hb
    by_cases h : b ∈ NativeCoverage.fourierClass ν hν
    · exact NativeCoverage.regular3_of_mem_fourierClass ν hν b h
    · exact outside b hb h

/-- At a common fixed viscosity, the native A/B obstruction reduction
identifies the all-Schwartz dyadic-box test with periodic QFB coverage. -/
theorem whole_boxes_iff_periodic_fourier_coverage {ν : ℝ} (hν : 0 < ν)
    (boxes : ExpandingBoxCriterion ν)
    (transfer : TowerObstruction ν ↔ PeriodicObstruction ν) :
    (∀ a : R3Ehrenfest.SmoothDatum, ∀ m : ℕ, CofinalBound (BoundedBox ν a m)) ↔
      Native.PeriodicFourierCoverage ν := by
  have ha : (∀ a : R3Ehrenfest.SmoothDatum, ∀ m : ℕ, CofinalBound (BoundedBox ν a m)) ↔
      R3Ehrenfest.NSE_A ν :=
    ⟨fun h a => (boxes a).mpr (h a), fun h a => (boxes a).mp (h a)⟩
  have hab := (equivalence_iff_tower_transfer_of_criterion ν hν boxes).mpr transfer
  exact ha.trans (hab.trans (Native.nseB_iff_periodicFourierCoverage ν hν))

/-- A counterexample to the viscosity union must use a single whole-space
datum for every viscosity. Its escaping horizon may vary with viscosity. -/
theorem coverage_iff_no_persistent_box_escape
    (boxes : ∀ v : PositiveViscosity, ExpandingBoxCriterion v.val) :
    (∀ a : R3Ehrenfest.SmoothDatum, ∃ v : PositiveViscosity, WholeRegular v.val a) ↔
      ¬ ∃ a : R3Ehrenfest.SmoothDatum, ∀ v : PositiveViscosity, ∃ m : ℕ,
        Escapes (BoundedBox v.val a m) := by
  classical
  constructor
  · intro cover obstruction
    obtain ⟨a, he⟩ := obstruction
    obtain ⟨v, hreg⟩ := cover a
    obtain ⟨m, hm⟩ := he v
    exact (escapes_iff_not_cofinal _).mp hm (((boxes v) a).mp hreg m)
  · intro hn a
    by_contra hreg
    apply hn
    refine ⟨a, ?_⟩
    intro v
    by_contra hnone
    apply hreg
    refine ⟨v, ((boxes v) a).mpr ?_⟩
    intro m
    by_contra hbad
    exact hnone ⟨m, (escapes_iff_not_cofinal _).mpr hbad⟩

/-- An actual periodic trajectory bounds the square-gradient charge on the
closed window of physical length m+1 at all preterminal times. -/
def ChargeBound (u : Velocity) (τ : ℝ≥0∞) (m K : ℕ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) ((m : ℝ) + 1), ENNReal.ofReal t < τ →
    Native.sliceFourierCharge (u t) ≤ (K : ℝ)

/-- A periodic integer bound on a fixed window gives a common bound on
all sufficiently large dyadic periodizations of the whole-space datum.
The new bound and the first dyadic index may depend on the old bound and window. -/
def BoxComparison (ν : ℝ) (a : R3Ehrenfest.SmoothDatum)
    (u : Velocity) (τ : ℝ≥0∞) : Prop :=
  ∀ m : ℕ, Boxes.UniformBoxComparison
    (fun (_ : ℕ) (K : ℕ) => ChargeBound u τ m K) (BoundedBox ν a m)

/-- The dyadic reconstruction direction and the quantitative comparison
carry a single periodic regularity witness to the whole space. -/
theorem whole_regular_of_box_comparison {ν : ℝ} (hν : 0 < ν)
    (a : R3Ehrenfest.SmoothDatum) {b : Field}
    {u : Velocity} {p : Pressure} {τ : ℝ≥0∞}
    (front : MaximalClassicalFront ν b u p τ)
    (reconstruct : (∀ m : ℕ, CofinalBound (BoundedBox ν a m)) → WholeRegular ν a)
    (compare : BoxComparison ν a u τ) (hreg : Native.Regular3 ν b) :
    WholeRegular ν a := by
  have htop := (Native.regular3_iff_lifetime_top ν hν b u p τ front).mp hreg
  apply reconstruct
  intro m
  apply Boxes.cofinal_of_comparison (compare m)
  have hbefore : ENNReal.ofReal ((m : ℝ) + 1) < τ := by
    rw [htop]
    exact ENNReal.ofReal_lt_top
  obtain ⟨B, hB⟩ := (Native.frontFourierBound_iff ν hν b u p τ front
    ((m : ℝ) + 1) (by positivity)).mpr hbefore
  obtain ⟨K, hK⟩ := exists_nat_gt B
  refine ⟨K, ?_⟩
  intro N
  refine ⟨N, le_rfl, ?_⟩
  intro t ht hactive
  exact (hB t ht hactive).trans hK.le

/-- Select the periodic datum before choosing its viscosity. The witness
given by the native periodic union is preserved in the whole-space solution. -/
theorem joint_witness_of_box_comparison (a : R3Ehrenfest.SmoothDatum)
    (b : Field) (hb : SmoothSigmaZero b)
    (reconstruct : ∀ v : PositiveViscosity,
      (∀ m : ℕ, CofinalBound (BoundedBox v.val a m)) → WholeRegular v.val a)
    (compare : ∀ (v : PositiveViscosity) (u : Velocity) (p : Pressure) (τ : ℝ≥0∞),
      MaximalClassicalFront v.val b u p τ → BoxComparison v.val a u τ) :
    ∃ v : PositiveViscosity, Native.Regular3 v.val b ∧ WholeRegular v.val a := by
  have hmem : b ∈ ⋃ v : PositiveViscosity, {f : Field | Native.Regular3 v.val f} := by
    rw [monster_theorem_three_regular]
    exact hb
  obtain ⟨v, hreg⟩ := Set.mem_iUnion.mp hmem
  obtain ⟨τ, u, p, front⟩ :=
    smooth_datum_maximal_classical_front_exists v.val v.property b hb
  exact ⟨v, hreg, whole_regular_of_box_comparison v.property a front
    (reconstruct v) (compare v u p τ front) hreg⟩

end ModifiedNSE.NativeBoxes
