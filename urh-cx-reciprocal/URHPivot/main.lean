import URHConditional.main
import URHPivot.Spine.Factors
import URHPivot.Spine.Budget
import URHPivot.Spine.Mixed
import URHPivot.Spine.Tail
import URHPivot.Spine.Classify
import URHPivot.Spine.LogBlock

/-!
URH · Work order S01, S03, S02. The project predicates are imported unchanged.
The new arithmetic results concern the form of a certificate and the exact
test at each size. No particular registry is asserted to pass cofinally.
-/
set_option autoImplicit false

namespace URHConditional.Pivot

open LanglandsAssembly TheEndOfRH

theorem partA_exact (C : ℕ → Code) :
    PartA C ↔ ∀ r M : ℕ, ∃ m : ℕ, M ≤ m ∧ Pass (C r) m :=
  Iff.rfl

theorem partB_exact (h : ℕ → ℕ → ℝ) :
    PartB h ↔ ∀ (r d : ℕ) (v : Fin d → ℝ), 0 ≤ quad (kernel (h r)) d v :=
  Iff.rfl

/-- S01 in terms of finite integer tests at arbitrarily late sizes. -/
def CofinalTests (C : ℕ → Code) : Prop :=
  ∀ r M : ℕ, ∃ m : ℕ, M ≤ m ∧ test (C r) m = true

theorem stage01_iff_tests (C : ℕ → Code) : Stage01 C ↔ CofinalTests C := by
  constructor
  · intro a r M
    obtain ⟨m, hm, hp⟩ := a r M
    exact ⟨m, hm, (pass_iff_test _ _).mp hp⟩
  · intro a r M
    obtain ⟨m, hm, hp⟩ := a r M
    exact ⟨m, hm, (pass_iff_test _ _).mpr hp⟩

theorem stage01_iff_forms (C : ℕ → Code) :
    Stage01 C ↔ ∀ r M : ℕ, ∃ m : ℕ, M ≤ m ∧ 0 < m ∧ Positive (matrix (C r) m) := by
  constructor
  · intro a r M
    obtain ⟨m, hm, hp⟩ := a r M
    exact ⟨m, hm, (pass_iff_positive _ _).mp hp⟩
  · intro a r M
    obtain ⟨m, hm, hp⟩ := a r M
    exact ⟨m, hm, (pass_iff_positive _ _).mpr hp⟩

/-- A concrete S01 subproblem, with the all-size bound still explicit. -/
theorem pilot_stage01 (a : PilotAll) : Stage01 pilot :=
  pilot_of_all a

/-- The order here is the requested order of work. -/
theorem ordered (U : UniversalCompletedLFamily) (C : ℕ → Code) (h : ℕ → ℕ → ℝ)
    (s01 : Stage01 C) (s03 : Stage03 h U) (s02 : Stage02 C h) :
    UNIVERSAL_RH U :=
  urh_conditional U C h s01 s02 s03

theorem from_tests (U : UniversalCompletedLFamily) (C : ℕ → Code) (h : ℕ → ℕ → ℝ)
    (tests : CofinalTests C)
    (s03 : PartB h → UNIVERSAL_RH U) (s02 : PartA C → PartB h) :
    UNIVERSAL_RH U :=
  ordered U C h ((stage01_iff_tests C).mpr tests) s03 s02

/-- Instantiation at every representative of the original eight-sector registry. -/
theorem catalogue_integer_iff {F : RHFamilyData} (P : Registry.Providers F) :
    Stage01 (Registry.full P) ↔ CofinalTests (Registry.full P) :=
  stage01_iff_tests _

end URHConditional.Pivot

#print axioms URHConditional.urh_conditional
#print axioms URHConditional.Pivot.rationalElimination
#print axioms URHConditional.Pivot.pass_iff_test
#print axioms URHConditional.Pivot.pair_necessary
#print axioms URHConditional.Pivot.reject_late
#print axioms URHConditional.Pivot.late_registry
#print axioms URHConditional.Pivot.stage01_iff_forms
#print axioms URHConditional.Pivot.stage01_iff_tests
#print axioms URHConditional.Pivot.unseen
#print axioms URHConditional.Pivot.pilot_stage01
#print axioms URHConditional.Pivot.nonnegative_registry
#print axioms URHConditional.Pivot.ordered
#print axioms URHConditional.Pivot.from_tests

#print axioms URHConditional.Pivot.catalogue_integer_iff
#print URHConditional.Pivot.character_unmixed
#print axioms URHConditional.Pivot.character_unmixed
#print URHConditional.Pivot.full_registry_iff
#print axioms URHConditional.Pivot.full_registry_iff

#print axioms URHConditional.Pivot.zeta_iff
#print axioms URHConditional.Pivot.zeta_mixed_necessary

#print axioms URHConditional.Pivot.zeta_pairs
#print axioms URHConditional.Pivot.character_pairs
#print axioms URHConditional.Pivot.zeta_iff_three
#print axioms URHConditional.Pivot.character_iff_three
#print axioms URHConditional.Pivot.zeta_pass_small
#print axioms URHConditional.Pivot.character_pass_small

#print axioms URHConditional.Pivot.integer_minors
#print axioms URHConditional.Pivot.zeta_tail
#print axioms URHConditional.Pivot.character_tail
#print axioms URHConditional.Pivot.stage01_requires_zeta_tail
#print axioms URHConditional.Pivot.stage01_iff_residual

#print axioms URHConditional.Pivot.cauchy_psd
#print axioms URHConditional.Pivot.approxH_psd
#print axioms URHConditional.Pivot.window_positive
#print axioms URHConditional.Pivot.zeta_last_block
#print axioms URHConditional.Pivot.character_last_block

#print axioms URHConditional.Pivot.split_high
#print axioms URHConditional.Pivot.zeta_reduced
#print axioms URHConditional.Pivot.character_reduced
#print axioms URHConditional.Pivot.stage01_of_reduced

#print axioms URHConditional.Pivot.basic_iff_all
#print axioms URHConditional.Pivot.stage01_iff_reduced
#print axioms URHConditional.Pivot.anchor_required

#print axioms URHConditional.Pivot.harmonic_lower
#print axioms URHConditional.Pivot.pole_lower
#print axioms URHConditional.Pivot.log_positive
#print axioms URHConditional.Pivot.zeta_log
#print axioms URHConditional.Pivot.character_log
