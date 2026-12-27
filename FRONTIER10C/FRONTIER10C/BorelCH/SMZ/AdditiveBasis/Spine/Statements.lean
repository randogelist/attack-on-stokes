import FRONTIER10C.BorelCH.SMZ.main

namespace FRONTIER10C.BorelCH

open scoped Pointwise

set_option autoImplicit false

/-- A single strong measure zero set of size aleph one whose two-fold
sumset is the entire real line. Repeated summands are allowed. -/
def SMZAdditiveBasis : Prop :=
  ∃ S : Set ℝ, StrongMeasureZero S ∧ Cardinal.mk ↥S = Cardinal.aleph 1 ∧
    S + S = Set.univ

def T07_AdditiveForward : Prop := CH → SMZAdditiveBasis

def T08_AdditiveReverse : Prop := SMZAdditiveBasis → CH

def T09_AdditiveEquivalence : Prop := CH ↔ SMZAdditiveBasis

def T10_AdditiveChain : Prop :=
  (BorelIsometry ↔ CH) ∧ (CH ↔ SMZAdditiveBasis) ∧
    (BorelIsometry ↔ SMZAdditiveBasis) ∧ (SMZAdditiveBasis → ¬ BorelConjecture)

/-- First summands parametrizing ordered representations r = x + (r - x). -/
def sumFiber (S : Set ℝ) (r : ℝ) : Set ℝ :=
  {x : ℝ | x ∈ S ∧ r - x ∈ S}

/-- One fixed set must still cover every target sum after any countable deletion. -/
def SurvivesCountableDeletion (S : Set ℝ) : Prop :=
  ∀ D : Set ℝ, D.Countable → (S \ D) + (S \ D) = Set.univ

def T11_FiberCriterion : Prop :=
  ∀ S : Set ℝ, SurvivesCountableDeletion S ↔ ∀ r : ℝ, ¬ (sumFiber S r).Countable

def T12_DeletionEquivalence : Prop :=
  CH ↔ ∃ S : Set ℝ, StrongMeasureZero S ∧ Cardinal.mk ↥S = Cardinal.aleph 1 ∧
    SurvivesCountableDeletion S

def T13_MultiplicityEquivalence : Prop :=
  CH ↔ ∃ S : Set ℝ, StrongMeasureZero S ∧ Cardinal.mk ↥S = Cardinal.aleph 1 ∧
    ∀ D : Set ℝ, D.Countable → ∀ r : ℝ,
      Cardinal.mk ↥(sumFiber (S \ D) r) = Cardinal.aleph 1

end FRONTIER10C.BorelCH
