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
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Order.Lattice

namespace CollatzMonks.CriticalResidue
noncomputable section
open Finset Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000

/-! Positive inclusive counts, zero-based progression indices, and ordinary time. -/

def step (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else 3 * x + 1

def reachesOne (x : ℕ) : Prop := ∃ k : ℕ, step^[k] x = 1

def hitBy (T x : ℕ) : Prop := ∃ k : ℕ, k ≤ T ∧ step^[k] x = 1

def count (n : ℕ) : ℕ := ((Icc 1 n).filter reachesOne).card

def apCount (u r n : ℕ) : ℕ :=
  ((range n).filter (fun i => reachesOne (u*i + r))).card

def HasDensity (δ : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (count n : ℝ) / n) atTop (𝓝 δ)

def AllProgressions (δ : ℝ) : Prop :=
  ∀ u r : ℕ, r < u →
    Tendsto (fun n : ℕ => (apCount u r n : ℝ) / n) atTop (𝓝 δ)

def deadline (n : ℕ) : ℕ :=
  ⌊(3 / Real.log (4 / 3)) * Real.log (n : ℝ)⌋₊

def timedCount (T n : ℕ) : ℕ := ((Icc 1 n).filter (hitBy T)).card

def apHits (T n : ℕ) : ℕ :=
  ((range n).filter (fun i => hitBy T (3*i + 2))).card

/-- Miss counts use exactly n terms, including the first term 2. -/
def J (n T : ℕ) : ℕ := n - apHits T n

def leastMiss (n : ℕ) : ℕ := n - apCount 3 2 n

def product (δ : ℝ) : ℝ := δ^2 * (1 - δ)

def ordinaryProduct (n : ℕ) : ℝ :=
  (count n : ℝ)^2 * (leastMiss n : ℝ) / (n : ℝ)^3

def centeredProduct (n : ℕ) : ℝ :=
  4 * (apHits (deadline n) n : ℝ)^2 *
    max (2 * (J n (deadline n) : ℝ) - (n : ℝ)) 0 / (n : ℝ)^3

/-- Only the two shifted instances needed from the centered law. -/
def CenteredPrefix (δ : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (timedCount (deadline n + 2) (2*n) : ℝ) / n)
    atTop (𝓝 δ) ∧
  Tendsto (fun n : ℕ => (timedCount (deadline n + 1) n : ℝ) / n)
    atTop (𝓝 (δ/2))

theorem hitBy_mono {T U x : ℕ} (h : T ≤ U) (hx : hitBy T x) : hitBy U x := by
  obtain ⟨k, hk, h1⟩ := hx
  exact ⟨k, hk.trans h, h1⟩

theorem hitBy_eventual {T x : ℕ} (hx : hitBy T x) : reachesOne x := by
  obtain ⟨k, _, h1⟩ := hx
  exact ⟨k, h1⟩

end
end CollatzMonks.CriticalResidue
