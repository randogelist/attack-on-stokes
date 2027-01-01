import CollatzDeltaOne.PrimeTransfer.Prices.Grid

/-!
The numerical table is a single recurrence on five natural numbers.
At each step the old column supplies all five updates. This is the
column-wise version of table() in check.py. Only the comparison at
the last column remains as a numerical hypothesis.
-/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Prices
open Filter Finset Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000

namespace Columns

structure Column where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ

def get (s : Column) : ℕ → ℕ
  | 0 => s.a
  | 1 => s.b
  | 2 => s.c
  | 3 => s.d
  | _ => s.e

def advance (v f : ℕ) : ℕ := (262144*v + f)/262145
def root (i v : ℕ) : ℕ := roundedBid (num i) (den i) v

def nextColumn (j : ℕ) (s : Column) : Column :=
  ⟨advance s.a (root 1 s.b),
   advance s.b (root 2 s.c),
   advance s.c (root 3 s.d),
   advance s.d (root 4 s.e),
   advance s.e (if j = 0 then 0 else 6224790086443310388891794)⟩

def initial : Column := ⟨0,0,0,0,0⟩

def iterates : ℕ → Column
  | 0 => initial
  | j+1 => nextColumn j (iterates j)

def V (c : ℕ → Column) (i j : ℕ) : ℕ := get (c j) i
def F (c : ℕ → Column) (i j : ℕ) : ℕ := root i (V c i j)

/-- Stating the comparison for an arbitrary solution keeps the recursion
symbolic. The equations determine a unique sequence of columns. -/
def crossing : Prop := ∀ c : ℕ → Column, c 0 = initial →
    (∀ j, c (j+1) = nextColumn j (c j)) → 858501337661419686520291 ≤ F c 0 openingSteps

theorem unique (c : ℕ → Column) (zero : c 0 = initial)
    (step : ∀ j, c (j+1) = nextColumn j (c j)) : c = iterates := by
  funext j
  induction j with
  | zero => exact zero
  | succ j ih => rw [step, ih, iterates]

private def assembleGrid (c : ℕ → Column) (zero : c 0 = initial)
    (step : ∀ j, c (j+1) = nextColumn j (c j)) (h : crossing) : Grid where
  V := V c
  F := F c
  zero := by
    intro i hi
    rw [V, zero]
    interval_cases i <;> rfl
  one := by
    change (c (0+1)).e = 0
    rw [step, zero] <;> rfl
  middle := by
    intro i hi j _
    rw [V, step]
    interval_cases i <;> exact le_rfl
  last := by
    intro j hj _
    have hn : j ≠ 0 := by omega
    change (c (j+1)).e ≤ (262144*(c j).e + 6224790086443310388891794)/(262144+1)
    rw [step, nextColumn, if_neg hn] <;> exact le_rfl
  rounded := fun _ _ _ _ => le_rfl
  crossing := h c zero step

def grid (h : crossing) : Grid :=
  assembleGrid iterates rfl (fun j => by rw [iterates]) h

#print axioms grid

end Columns
end CollatzDeltaOne.PrimeTransfer.Prices
end
