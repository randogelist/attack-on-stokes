import Mathlib

/-! Common count convention and the exact payment from §3 of HarvestTransfer. -/
namespace CollatzDeltaOne.HarvestTransfer
noncomputable section
open Finset Filter Topology
open scoped Classical
set_option autoImplicit false
set_option exponentiation.threshold 100000

def step (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3*n+1

def reachesOne (x : ℕ) : Prop := ∃ k : ℕ, step^[k] x = 1

def count (N : ℕ) : ℕ := ((Icc 1 N).filter reachesOne).card

def apCount (u r n : ℕ) : ℕ :=
  ((range n).filter (fun i => reachesOne (u*i+r))).card

def HasDensity (δ : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (count n : ℝ) / n) atTop (𝓝 δ)

def ηNum : ℕ := 6 * (7114264 * 100) * 3^531

def ηDen : ℕ := 5 * (104 * 512000000000) * 2^(755 + 19534 + 18469 + 120)

end
end CollatzDeltaOne.HarvestTransfer
