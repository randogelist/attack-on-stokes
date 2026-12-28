import GeometricRefinement
import NaturalToLog

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

noncomputable section

namespace ConditionalClosure

open CollatzAP

/-- The external input uses actual ordinary predecessors of positive a with
a not divisible by 3, exactly as in the inherited density anchor. -/
abbrev MazurInput := CollatzDensity.PredecessorDensity

def SaturationMassNull : Prop := LowerLogZero (Saturation DInf)

theorem bad_log_null_implies_collatz (mazur : MazurInput)
    (null_mass : LowerLogZero Bad) :
    CollatzDensity.OrdinaryCollatz := by
  apply CollatzDensity.collatz_iff_ordinary.mp
  intro n hn
  by_contra hbad
  have hd := CollatzDensity.bad_positiveLower mazur (show Bad n from ⟨hn, hbad⟩)
  exact positive_lower_log_excludes_zero (natural_to_log_transfer Bad hd) null_mass

/-- Minimal closure route: direct nullity of the full orbit saturation. -/
theorem direct_conditional_closure (mazur : MazurInput)
    (null_mass : SaturationMassNull) : CollatzDensity.OrdinaryCollatz := by
  apply bad_log_null_implies_collatz mazur
  simpa only [SaturationMassNull, saturation_eq_bad] using null_mass

/-- Full tail-plus-finite-classes route, with every live premise exposed. -/
theorem finite_classes_conditional_closure (mazur : MazurInput)
    (tao : TaoTailInput) (finite_mass : FiniteClassNull) :
    CollatzDensity.OrdinaryCollatz :=
  bad_log_null_implies_collatz mazur
    (finite_class_null_implies_bad_null tao finite_mass)

theorem direct_conditional_closure_liminf (mazur : MazurInput)
    (null_mass : Filter.liminf (logMass (Saturation DInf)) Filter.atTop = 0) :
    CollatzDensity.OrdinaryCollatz :=
  direct_conditional_closure mazur
    ((lower_log_zero_iff_liminf_zero _).mpr null_mass)

theorem finite_classes_conditional_closure_liminf (mazur : MazurInput) (tao : TaoTailInput)
    (finite_mass : ∀ Y : ℕ, 2 ≤ Y → Filter.liminf (W Y) Filter.atTop = 0) :
    CollatzDensity.OrdinaryCollatz := by
  apply finite_classes_conditional_closure mazur tao
  intro Y hY
  exact (lower_log_zero_iff_liminf_zero (SmallClasses Y)).mpr (finite_mass Y hY)

theorem collatz_implies_no_bad (h : CollatzDensity.OrdinaryCollatz) :
    ∀ n, ¬ Bad n := by
  intro n hn
  exact hn.2 ((CollatzDensity.terminates_iff_ordinary n).mpr (h n hn.1))

theorem collatz_implies_bad_null (h : CollatzDensity.OrdinaryCollatz) :
    LowerLogZero Bad := by
  intro ε hε X₀
  refine ⟨max X₀ 2, le_max_left _ _, le_max_right _ _, ?_⟩
  have heq := logMass_congr (p := Bad) (q := fun _ => False)
    (fun n => iff_false_intro (collatz_implies_no_bad h n)) (max X₀ 2)
  rw [heq, logMass_empty]
  exact hε

theorem collatz_iff_saturation_null (mazur : MazurInput) :
    CollatzDensity.OrdinaryCollatz ↔ SaturationMassNull := by
  constructor
  · intro h
    simpa only [SaturationMassNull, saturation_eq_bad] using
      collatz_implies_bad_null h
  · exact direct_conditional_closure mazur

theorem collatz_iff_finite_class_null (mazur : MazurInput) (tao : TaoTailInput) :
    CollatzDensity.OrdinaryCollatz ↔ FiniteClassNull :=
  ⟨fun h => bad_null_implies_finite_class_null (collatz_implies_bad_null h),
    finite_classes_conditional_closure mazur tao⟩

/-- A counterexample would force a uniformly positive mass in one fixed
finite window, precisely contradicting FiniteClassNull. -/
theorem counterexample_forces_finite_window (mazur : MazurInput) (tao : TaoTailInput)
    {n : ℕ} (hn : Bad n) :
    ∃ Y : ℕ, 2 ≤ Y ∧ ∃ ε : ℝ, 0 < ε ∧ ∃ X₀ : ℕ,
      ∀ X : ℕ, X₀ ≤ X → ε ≤ W Y X := by
  obtain ⟨δ, hδ, X₀, hlarge⟩ :=
    natural_to_log_transfer Bad (CollatzDensity.bad_positiveLower mazur hn)
  obtain ⟨Y, hY, htail⟩ := tao_error_small tao (show 0 < δ / 2 by linarith)
  refine ⟨Y, hY, δ / 2, by linarith, max X₀ 2, ?_⟩
  intro X hX
  have hb := hlarge X (le_trans (le_max_left _ _) hX)
  have hs := (bad_mass_tail_bound tao hY
    (le_trans (le_max_right _ _) hX)).2
  linarith

/-- The three remaining project inputs. The geometric estimate and the
natural-to-log transfer are now supplied by unconditional package theorems. -/
structure FullConditionalInputs where
  mazur : MazurInput
  tao : TaoTailInput
  finite_mass : FiniteClassNull

theorem full_conditional_closure (h : FullConditionalInputs) :
    CollatzDensity.OrdinaryCollatz :=
  finite_classes_conditional_closure h.mazur h.tao h.finite_mass

theorem full_conditional_anchor (h : FullConditionalInputs) :
    Saturation DInf = Bad ∧ NaturalDensityZero DInf ∧
      LowerLogZero Bad ∧ CollatzDensity.OrdinaryCollatz :=
  ⟨saturation_eq_bad,
    dinf_natural_density_zero,
    finite_class_null_implies_bad_null h.tao h.finite_mass,
    full_conditional_closure h⟩

end ConditionalClosure
