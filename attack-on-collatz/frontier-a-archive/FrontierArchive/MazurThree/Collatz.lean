import Lean.Elab.Tactic.Omega
import Lean.Elab.Tactic.NormCast
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Rat.Floor
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# File 1 of 3: ordinary Collatz

Read `CollatzBrutalChain.C`, `iterate`, and `Collatz` immediately below.
The reader-facing name is `CollatzProblem.Conjecture` at the end.
Only ordinary dynamics and elementary iteration lemmas are defined here.
There is no density premise, Frontier premise, or project axiom in this file.

Existing namespace names are retained so all inherited proof bodies can stay
unchanged. The three-file arrangement has not been compiled here.
-/

/-! SOURCE BLOCK: BrutalChain_ordinary_definitions -/
section Source_BrutalChain_ordinary_definitions

namespace CollatzBrutalChain

/-- Ordinary Collatz map, stopped only by the proposition below. -/
def C (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

def iterate (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => iterate f k (f n)

/-- The ordinary Collatz conjecture. -/
def Collatz : Prop :=
  ∀ n : ℕ, 0 < n → ∃ k : ℕ, iterate C k n = 1

end CollatzBrutalChain

end Source_BrutalChain_ordinary_definitions

/-! SOURCE BLOCK: Framework/OrdinaryDynamics.lean -/
section Source_Framework_OrdinaryDynamics_lean

/-! Ordinary map and iteration only. Extracted unchanged from the inherited
RankToCollatz module. No rank function or rank hypothesis occurs here. -/

namespace PoincareSecond

/-- Finite iteration, with a recursion convenient for prefixing one step. -/
def iterateMap (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => iterateMap f k (f n)

/-- The ordinary, unaccelerated Collatz map. -/
def ordinaryCollatz (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The ordinary Collatz orbit reaches `1` after finitely many steps. -/
def OrdinaryReachesOne (n : ℕ) : Prop :=
  ∃ k : ℕ, iterateMap ordinaryCollatz k n = 1

/-- Split a finite iteration into a prefix and a suffix. -/
theorem iterateMap_add (f : ℕ → ℕ) (a b n : ℕ) :
    iterateMap f (a + b) n = iterateMap f b (iterateMap f a n) := by
  induction a generalizing n with
  | zero =>
      simp [iterateMap]
  | succ a ih =>
      simpa only [Nat.succ_add, iterateMap] using ih (f n)

end PoincareSecond

end Source_Framework_OrdinaryDynamics_lean

/-! SOURCE BLOCK: Framework/JointDynamics.lean -/
section Source_Framework_JointDynamics_lean

/-!
# One ordinary Collatz dynamics for the joint package

All declarations below are proved from the supplied arithmetic definitions.
No research assumption and no new axiom is introduced. This file has not
been run through a Lean compiler in the current workspace.
-/

namespace JointCollatz

abbrev step := PoincareSecond.ordinaryCollatz
abbrev iter := PoincareSecond.iterateMap step
abbrev Reaches := PoincareSecond.OrdinaryReachesOne

def Collatz : Prop := ∀ n : ℕ, 0 < n → Reaches n

@[simp] theorem iter_zero (n : ℕ) : iter 0 n = n := rfl

theorem iter_succ_first (k n : ℕ) :
    iter (k + 1) n = iter k (step n) := rfl

theorem iter_succ_last (k n : ℕ) :
    iter (k + 1) n = step (iter k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
      change iter (k + 1) (step n) = step (iter k (step n))
      exact ih (step n)

theorem iter_add (a b n : ℕ) :
    iter (a + b) n = iter b (iter a n) :=
  PoincareSecond.iterateMap_add step a b n

theorem step_pos {n : ℕ} (hn : 0 < n) : 0 < step n := by
  by_cases hp : n % 2 = 0
  · simp only [step, PoincareSecond.ordinaryCollatz, if_pos hp]
    omega
  · simp only [step, PoincareSecond.ordinaryCollatz, if_neg hp]
    omega

theorem iter_pos (k : ℕ) {n : ℕ} (hn : 0 < n) : 0 < iter k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih =>
      rw [iter_succ_first]
      exact ih (n := step n) (step_pos hn)

theorem reaches_one : Reaches 1 := ⟨0, rfl⟩

/-- The target cycle is handled explicitly in the forward implication. -/
theorem reaches_step_iff (n : ℕ) : Reaches (step n) ↔ Reaches n := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    exact hk
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
        have hn : n = 1 := hk
        subst n
        refine ⟨2, ?_⟩
        norm_num [step, PoincareSecond.ordinaryCollatz,
          PoincareSecond.iterateMap]
    | succ k =>
        exact ⟨k, hk⟩

theorem reaches_iter_iff (k n : ℕ) :
    Reaches (iter k n) ↔ Reaches n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
      rw [iter_succ_first]
      exact (ih (step n)).trans (reaches_step_iff n)

theorem reaches_of_iter_eq {k n m : ℕ}
    (hiter : iter k n = m) (hm : Reaches m) : Reaches n := by
  apply (reaches_iter_iff k n).mp
  rw [hiter]
  exact hm

theorem reaches_iff_of_iter_eq {a b n m : ℕ}
    (hjoin : iter a n = iter b m) : Reaches n ↔ Reaches m := by
  calc
    Reaches n ↔ Reaches (iter a n) := (reaches_iter_iff a n).symm
    _ ↔ Reaches (iter b m) := by rw [hjoin]
    _ ↔ Reaches m := reaches_iter_iff b m

end JointCollatz

end Source_Framework_JointDynamics_lean

/-! Public names for the ordinary problem. These are transparent aliases. -/
namespace CollatzProblem

abbrev step : ℕ → ℕ := CollatzBrutalChain.C
abbrev orbit (k n : ℕ) : ℕ := CollatzBrutalChain.iterate step k n
abbrev Conjecture : Prop := CollatzBrutalChain.Collatz

end CollatzProblem
