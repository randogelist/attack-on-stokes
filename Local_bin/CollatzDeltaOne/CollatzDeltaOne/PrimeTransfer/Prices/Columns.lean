import CollatzDeltaOne.PrimeTransfer.Prices.Grid

/-!
The numerical table is a single recurrence on five natural numbers.
At each step the old column supplies all five updates. This is the
column-wise version of table() in check.py. The threshold is supplied by
the independent polynomial checks in Certificate.lean.
-/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Prices
open Filter Finset Topology
set_option autoImplicit false
set_option maxHeartbeats 205000
set_option maxRecDepth 768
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

/-- Keep arithmetic inside the symbolic recurrence behind its defining
equations. This prevents reduction of large divisions during elaboration. -/
private def operation (f : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ :=
  Classical.choose (show ∃ g, g = f from ⟨f,rfl⟩)

private theorem operation_eq (f : ℕ → ℕ → ℕ) : operation f = f :=
  Classical.choose_spec (show ∃ g, g = f from ⟨f,rfl⟩)

def advance := operation (fun v f => (262144*v+f)/262145)
def root := operation (fun i v => roundedBid (num i) (den i) v)

theorem advance_eq (v f : ℕ) : advance v f = (262144*v+f)/262145 := by
  rw [advance, operation_eq]
theorem root_eq (i v : ℕ) : root i v = roundedBid (num i) (den i) v := by
  rw [root, operation_eq]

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

def crossing : Prop := ∀ c : ℕ → Column, c 0 = initial →
    (∀ j, c (j+1) = nextColumn j (c j)) → 858501148000000000000000 ≤ F c 0 openingSteps

private theorem mid (j : ℕ) (s : Column) (i : ℕ) (hi : i < 4) :
    get (nextColumn j s) i = advance (get s i) (root (i+1) (get s (i+1))) := by
  interval_cases i <;> rfl

private theorem firstStep : (nextColumn 0 initial).e = 0 := by
  change advance 0 0 = 0
  rw [advance_eq] <;> decide

private def assembleGrid (c : ℕ → Column) (hz : c 0 = initial)
    (step : ∀ j, c (j+1) = nextColumn j (c j)) (cert : crossing) : Grid where
  V := V c
  F := F c
  zero := by
    intro i hi
    rw [V, hz]
    interval_cases i <;> rfl
  one := by
    change (c (0+1)).e = 0
    rw [step, hz]
    exact firstStep
  middle := by
    intro i hi j _
    rw [V, step, mid _ _ i hi, advance_eq] <;> exact le_rfl
  last := by
    intro j hj _
    have hn : j ≠ 0 := Nat.ne_of_gt hj
    change (c (j+1)).e ≤ (262144*(c j).e + 6224790086443310388891794)/(262144+1)
    rw [step, nextColumn, if_neg hn]
    exact (advance_eq _ _).le
  rounded := fun i _ k _ => (root_eq i (V c i k)).le
  crossing := cert c hz step

def grid (cert : crossing) : Grid :=
  assembleGrid iterates rfl (fun j => by rw [iterates]) cert

#print axioms grid

end Columns
end CollatzDeltaOne.PrimeTransfer.Prices
end
