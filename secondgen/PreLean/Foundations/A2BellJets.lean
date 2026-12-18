import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# A2 — Complete exponential Bell polynomial recurrence

The recurrence is total and structurally indexed by n. The canonical
sequence uses well-founded recursion with a bounded lookup. The
analytic jet formula requires a local logarithm chart.
-/

noncomputable section
open scoped BigOperators

namespace Secondgen.Foundations.A2

def bellStep (B : ℕ → MvPolynomial ℕ ℚ) (n : ℕ) :
    MvPolynomial ℕ ℚ :=
  ∑ j ∈ Finset.range (n + 1),
    MvPolynomial.C (Nat.choose n j : ℚ) *
      B (n - j) * MvPolynomial.X (j + 1)

def SatisfiesBellRecurrence (B : ℕ → MvPolynomial ℕ ℚ) : Prop :=
  B 0 = 1 ∧ ∀ n, B (n + 1) = bellStep B n

structure BellSequence where
  value : ℕ → MvPolynomial ℕ ℚ
  recurrence : SatisfiesBellRecurrence value

def BellRecurrenceUnique : Prop :=
  ∀ B C : ℕ → MvPolynomial ℕ ℚ,
    SatisfiesBellRecurrence B →
    SatisfiesBellRecurrence C →
    ∀ n, B n = C n

def LogJetCompatibility
    (g : ℂ → ℂ) (u : ℕ → ℂ) (z : ℂ) : Prop :=
  ∀ j, iteratedDeriv (j + 1) g z = u j

def LocalLogChart (f g : ℂ → ℂ) (z : ℂ) : Prop :=
  ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧
    ∀ w ∈ U, f w = Complex.exp (g w)

/-- Evaluation of the universal Bell polynomial at the supplied jet. -/
structure JetEvaluation (u : ℕ → ℂ) where
  evaluate : MvPolynomial ℕ ℚ →+* ℂ
  evaluate_X : ∀ i,
    evaluate (MvPolynomial.X i) =
      if i = 0 then 0 else u (i - 1)

/-- The analytic identity, conditional on a compatible local logarithm
and a ring-hom evaluation agreeing with its derivative coordinates. -/
def AnalyticBellJetTarget
    (f g : ℂ → ℂ) (u : ℕ → ℂ)
    (B : ℕ → MvPolynomial ℕ ℚ) : Prop :=
  ∀ (J : JetEvaluation u) z,
    LocalLogChart f g z →
    LogJetCompatibility g u z →
    ∀ m,
      iteratedDeriv m f z = f z * J.evaluate (B m)



theorem bellRecurrence_unique : BellRecurrenceUnique := by
  intro B C hB hC n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact hB.1.trans hC.1.symm
    | succ k =>
      rw [hB.2 k, hC.2 k]
      unfold bellStep
      apply Finset.sum_congr rfl
      intro j _
      rw [ih (k - j) (Nat.lt_succ_of_le (Nat.sub_le k j))]

/-- Guard the lookup so that recursion decreases at every input. -/
def canonicalBell : ℕ → MvPolynomial ℕ ℚ
  | 0 => 1
  | n + 1 => bellStep (fun i => if h : i ≤ n then canonicalBell i else 0) n
termination_by m => m
decreasing_by exact Nat.lt_succ_of_le h

theorem canonicalBell_recurrence : SatisfiesBellRecurrence canonicalBell := by
  constructor
  · rw [canonicalBell]
  · intro n
    rw [canonicalBell (n + 1)]
    unfold bellStep
    apply Finset.sum_congr rfl
    intro j _
    simp only [dif_pos (Nat.sub_le n j)]

def canonicalSequence : BellSequence :=
  ⟨canonicalBell, canonicalBell_recurrence⟩

theorem bell_existsUnique : ∃! B, SatisfiesBellRecurrence B := by
  refine ⟨canonicalBell, canonicalBell_recurrence, ?_⟩
  intro B hB
  exact funext (bellRecurrence_unique B canonicalBell hB canonicalBell_recurrence)

/-- Supply both the normalized polynomial sequence and local smoothness.
The original target is still available for compatibility. -/
def SmoothBellJetTarget
    (f g : ℂ → ℂ) (u : ℕ → ℂ) (B : BellSequence) : Prop :=
  ∀ (J : JetEvaluation u) (z : ℂ),
    LocalLogChart f g z →
    (∀ n : ℕ, ContDiffAt ℂ n g z) →
    LogJetCompatibility g u z →
    ∀ m : ℕ, iteratedDeriv m f z = f z * J.evaluate (B.value m)

theorem normalized_constant (B : BellSequence) {u : ℕ → ℂ}
    (J : JetEvaluation u) (w : ℂ) :
    w * J.evaluate (B.value 0) = w := by
  rw [B.recurrence.1, map_one, mul_one]

end Secondgen.Foundations.A2
