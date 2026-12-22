import URHConditional.Spine.Grid
import UniversalRH.Statement
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false
noncomputable section

namespace URHConditional

open LanglandsAssembly TheEndOfRH

/-!
For a fixed registry C, its proposed exact samples h and the intended family U.
The marker !=! is reserved for each independently proved stage.
01  Standard foundations → PartA C
02  PartA C → PartB h
03  PartB h → UNIVERSAL_RH U

The composition does not certify any of the three premises.
A concrete application must identify the codes and cover the marked family.
-/

/-- Arbitrarily late exact rational certificates, separately for every row. -/
abbrev PartA (C : ℕ → Code) : Prop := CX_PICK C

def kernel (h : ℕ → ℝ) (i j : ℕ) : ℝ :=
  (h i + h j) / (11 + (i : ℝ) + (j : ℝ))

def quad (A : ℕ → ℕ → ℝ) (d : ℕ) (v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, v i * A i.val j.val * v j

/-- Positive semidefiniteness in every fixed dimension at the exact samples. -/
def PartB (h : ℕ → ℕ → ℝ) : Prop :=
  ∀ (r d : ℕ) (v : Fin d → ℝ), 0 ≤ quad (kernel (h r)) d v

abbrev Stage01 (C : ℕ → Code) : Prop := PartA C
abbrev Stage02 (C : ℕ → Code) (h : ℕ → ℕ → ℝ) : Prop := PartA C → PartB h
abbrev Stage03 (h : ℕ → ℕ → ℝ) (U : UniversalCompletedLFamily) : Prop :=
  PartB h → UNIVERSAL_RH U

/-- A fixed negative direction excluding all late passes suffices for stage 02. -/
theorem stage02_of_persistent_failure (C : ℕ → Code) (h : ℕ → ℕ → ℝ)
    (exclude : ∀ (r d : ℕ) (v : Fin d → ℝ), quad (kernel (h r)) d v < 0 →
      ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ¬ Pass (C r) m) :
    Stage02 C h := by
  intro hA r d v
  by_contra bad
  obtain ⟨N, late⟩ := exclude r d v (lt_of_not_ge bad)
  obtain ⟨m, hm, ok⟩ := hA r N
  exact late m hm ok

/-- Three explicit premises for the exact project conclusion. -/
theorem urh_conditional
    (U : UniversalCompletedLFamily) (C : ℕ → Code) (h : ℕ → ℕ → ℝ)
    (hA : PartA C)
    (hAB : PartA C → PartB h)
    (hBURH : PartB h → UNIVERSAL_RH U) :
    UNIVERSAL_RH U :=
  hBURH (hAB hA)

theorem urh_of_stages
    (U : UniversalCompletedLFamily) (C : ℕ → Code) (h : ℕ → ℕ → ℝ)
    (stages : Stage01 C ∧ Stage02 C h ∧ Stage03 h U) :
    UNIVERSAL_RH U :=
  urh_conditional U C h stages.1 stages.2.1 stages.2.2

end URHConditional
end

#print URHConditional.urh_conditional
#print axioms URHConditional.urh_conditional
#print axioms URHConditional.urh_of_stages
#print axioms URHConditional.stage02_of_persistent_failure
