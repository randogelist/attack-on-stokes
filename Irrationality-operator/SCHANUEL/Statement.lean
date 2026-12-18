import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# Universal classical Schanuel statement

This file records the exact universal target and its finite-selection
formulation. It contains definitions only: neither formulation is assumed
as an axiom or asserted as proved here.

The input is an arbitrary finite Q-linearly independent tuple in C. No
FDSP2 code, analytic family, generic point, or exceptional-set hypothesis
appears in the root statement.
-/

noncomputable section

namespace NumberTheory.ClassicalSchanuel

/-- The two classical observations attached to each input coordinate:
the value and its ordinary complex exponential. -/
def observation (n : ℕ) (z : Fin n → ℂ) (i : Fin n × Bool) : ℂ :=
  if i.2 then Complex.exp (z i.1) else z i.1

/-- The field generated over Q by all values and their exponentials. -/
def observationField (n : ℕ) (z : Fin n → ℂ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (Set.range (observation n z))

/-- Universal classical Schanuel: arbitrary finite Q-linearly independent
complex tuples have the classical transcendence-degree lower bound n. -/
def CLASSICAL_SCHANUEL : Prop :=
  ∀ n : ℕ, 0 < n → ∀ z : Fin n → ℂ,
    LinearIndependent ℚ z →
      (n : Cardinal) ≤ Algebra.trdeg ℚ (observationField n z)

/-- The finite-selection formulation: among the 2n value/exponential
observations, some n indexed observations are algebraically independent.
This is the intended finite-generation equivalent of CLASSICAL_SCHANUEL;
the equivalence proof is a separate elementary bridge, not an axiom. -/
def CLASSICAL_SCHANUEL_FINITE_SELECTION : Prop :=
  ∀ n : ℕ, 0 < n → ∀ z : Fin n → ℂ,
    LinearIndependent ℚ z →
      ∃ J : Finset (Fin n × Bool),
        J.card = n ∧
        AlgebraicIndependent ℚ (fun j : J => observation n z j.1)

end NumberTheory.ClassicalSchanuel

end
