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

def column : ℕ → Column
  | 0 => ⟨0,0,0,0,0⟩
  | j+1 => nextColumn j (column j)

def V (i j : ℕ) : ℕ := get (column j) i
def F (i j : ℕ) : ℕ := root i (V i j)

/-- The only comparison required of the million-step computation. -/
def crossing : Prop := 858501337661419686520291 ≤ F 0 openingSteps

def grid (h : crossing) : Grid where
  V := V
  F := F
  zero := by
    intro i hi
    interval_cases i <;> rfl
  one := by rfl
  middle := by
    intro i hi j _
    unfold V F
    rw [column]
    interval_cases i <;> exact le_rfl
  last := by
    intro j hj _
    have hn : j ≠ 0 := by omega
    change (column (j+1)).e ≤ (262144*(column j).e + 6224790086443310388891794)/(262144+1)
    rw [column, nextColumn, if_neg hn]
    exact le_rfl
  rounded := fun _ _ _ _ => le_rfl
  crossing := h

#print axioms grid

end Columns
end CollatzDeltaOne.PrimeTransfer.Prices
end
