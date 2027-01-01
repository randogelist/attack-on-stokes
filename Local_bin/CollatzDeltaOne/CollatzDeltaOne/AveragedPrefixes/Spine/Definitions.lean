import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas

/-! Ordinary Collatz time, inclusive cutoffs, and progression counts. -/
namespace CollatzDeltaOne.AveragedPrefixes
noncomputable section
open Finset Filter Topology
open scoped Classical
set_option autoImplicit false

def step (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3*n+1

def reachesOne (n : ℕ) : Prop := ∃ k : ℕ, step^[k] n = 1

def count (n : ℕ) : ℕ := ((Icc 1 n).filter reachesOne).card

def HasDensity (δ : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (count n : ℝ) / n) atTop (𝓝 δ)

def apCount (u r n : ℕ) : ℕ :=
  ((range n).filter (fun i => reachesOne (u*i+r))).card

def AllProgressions (δ : ℝ) : Prop :=
  ∀ u r : ℕ, r < u →
    Tendsto (fun n : ℕ => (apCount u r n : ℝ) / n) atTop (𝓝 δ)

def ordinaryDefect (n : ℕ) : ℝ :=
  ((count n : ℝ) / n)^2 * (1 - (apCount 3 2 n : ℝ) / n)

def clock : ℝ := 3 / Real.log (4 / 3)

/-- Keeping the offset on the left avoids truncating a negative deadline at zero. -/
def byTime (c : ℝ) (d n x : ℕ) : Prop :=
  ∃ k : ℕ, step^[k] x = 1 ∧ (k : ℝ) + (d : ℝ) ≤ c * Real.log (n : ℝ)

def oldOdd (c : ℝ) (n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter (fun x => Odd x ∧ byTime c 19111 x x)

def earlySet (c : ℝ) (n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter (fun x => byTime c 77000 x x)

def earlyAP (c : ℝ) (n : ℕ) : Finset ℕ :=
  (range n).filter (fun j => byTime c 76994 n (3*j+2))

end
end CollatzDeltaOne.AveragedPrefixes
