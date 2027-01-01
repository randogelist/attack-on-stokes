import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Ordinary Collatz time. All interval counts include the right
endpoint unless defined with Finset.range. No transfer assumptions here. -/
namespace CollatzDeltaOne.BitwiseVisits
noncomputable section
open Finset Filter Topology
open scoped Classical
set_option autoImplicit false

def step (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else 3*x+1
def reachesOne (x : ℕ) : Prop := ∃ k : ℕ, step^[k] x = 1

def count (n : ℕ) : ℕ := ((Icc 1 n).filter reachesOne).card

def HasDensity (δ : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (count n : ℝ) / n) atTop (𝓝 δ)

def apCount (u r n : ℕ) : ℕ :=
  ((range n).filter (fun i => reachesOne (u*i+r))).card

def AllProgressions (δ : ℝ) : Prop :=
  ∀ u r : ℕ, r < u →
    Tendsto (fun n : ℕ => (apCount u r n : ℝ) / n) atTop (𝓝 δ)

def deadline (n : ℕ) : ℕ := ⌊(3 / Real.log (4 / 3)) * Real.log n⌋₊

def hits (n : ℕ) : ℕ :=
  ((range n).filter (fun j => ∃ k : ℕ, k ≤ deadline n ∧ step^[k] (3*j+2) = 1)).card

def misses (n : ℕ) : ℕ := n - hits n

theorem hits_le (n : ℕ) : hits n ≤ n := by
  unfold hits
  exact (card_filter_le _ _).trans_eq (card_range n)

theorem misses_add_hits (n : ℕ) : misses n + hits n = n :=
  Nat.sub_add_cancel (hits_le n)

theorem apCount_le (u r n : ℕ) : apCount u r n ≤ n := by
  unfold apCount
  exact (card_filter_le _ _).trans_eq (card_range n)

end
end CollatzDeltaOne.BitwiseVisits
