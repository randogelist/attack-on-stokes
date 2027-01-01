import Mathlib

/-! The four r5 definitions, kept independent of its row and shell arguments. -/
namespace CollatzDeltaOne.StrongestBound
noncomputable section
open Filter Topology

def step (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3*n+1

def reachesOne (n : ℕ) : Prop := ∃ k : ℕ, (step^[k]) n = 1

open scoped Classical in
def count (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter reachesOne).card

def HasDensity (δ : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (count n : ℝ) / n) atTop (𝓝 δ)

end
end CollatzDeltaOne.StrongestBound

namespace CollatzDeltaOne.StrongestBound.Unconditional
noncomputable section
open Finset Filter Topology
open scoped Classical
set_option autoImplicit false

def apCount (u r n : ℕ) : ℕ :=
  ((range n).filter (fun i => reachesOne (u*i+r))).card

def AllProgressions (δ : ℝ) : Prop :=
  ∀ u r : ℕ, r < u →
    Tendsto (fun n : ℕ => (apCount u r n : ℝ) / n) atTop (𝓝 δ)

theorem ap_le (u r n : ℕ) : apCount u r n ≤ n := by
  unfold apCount
  exact (card_filter_le _ _).trans_eq (card_range n)

theorem reaches_step (x : ℕ) : reachesOne (step x) ↔ reachesOne x := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k+1, by rw [Function.iterate_succ_apply, hk]⟩
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
      change x = 1 at hk
      subst x
      exact ⟨2, rfl⟩
    | succ k =>
      rw [Function.iterate_succ_apply] at hk
      exact ⟨k, hk⟩

theorem reaches_double (x : ℕ) : reachesOne (2*x) ↔ reachesOne x := by
  have hs : step (2*x) = x := by unfold step; split <;> omega
  rw [← reaches_step (2*x), hs]

end
end CollatzDeltaOne.StrongestBound.Unconditional
