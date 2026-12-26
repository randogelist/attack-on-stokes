import Spine.Bridges.Prelude
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Common data for the mixed Emporer transform. Vector components precede the
two lattice indices in Lean. In particular A i k n denotes the i-th component
of the paper's A[k,n]. Use Summable since a bare tsum also vanishes on a
divergent series. -/
set_option autoImplicit false

namespace EmporerAllDimensions
noncomputable section

open scoped BigOperators ComplexConjugate Classical

abbrev Lattice (d : ℕ) := Fin d → ℤ
abbrev Residual (b : ℕ) := Fin b → ℝ
abbrev ScalarArray (a b : ℕ) := Lattice (a + b) → Lattice b → ℂ
abbrev Coeff (a b : ℕ) := Fin (a + b) → ScalarArray a b
abbrev PairIndex (a b : ℕ) := Lattice (a + b) × Lattice b

def cube (b : ℕ) : Set (Residual b) :=
  {θ | ∀ j, -(1 / 2 : ℝ) ≤ θ j ∧ θ j < (1 / 2 : ℝ)}

def weightSq {d : ℕ} (k : Lattice d) : ℝ :=
  1 + 4 * Real.pi ^ 2 * ∑ j, (k j : ℝ) ^ 2

def levelTerm {a b : ℕ} (A : Coeff a b) (m : ℕ) (p : PairIndex a b) : ℝ :=
  weightSq p.1 ^ m * ∑ i, ‖A i p.1 p.2‖ ^ 2

def AllLevels {a b : ℕ} (A : Coeff a b) : Prop :=
  ∀ m : ℕ, Summable (levelTerm A m)

def Hermitian {a b : ℕ} (A : Coeff a b) : Prop :=
  ∀ i k n, A i (-k) n = conj (A i k n)

/-- Fourier matrix of multiplication by the h-th residual coordinate. -/
def entry {b : ℕ} (h : Fin b) (n l : Lattice b) : ℂ :=
  if n h ≠ l h ∧ ∀ j, j ≠ h → n j = l j then
    -Complex.I * (-1 : ℂ) ^ (n h - l h) /
      (2 * (Real.pi : ℂ) * ((n h - l h : ℤ) : ℂ))
  else 0

/-- Formula (3). Its identification with the cell multiplier requires analysis. -/
def X {a b : ℕ} (j : Fin (a + b)) (A : ScalarArray a b) : ScalarArray a b :=
  fun k n => (k j : ℂ) * A k n +
    Fin.append (fun _ : Fin a => (0 : ℂ))
      (fun h : Fin b => ∑' l : Lattice b, entry h n l * A k l) j

def Transverse {a b : ℕ} (A : Coeff a b) : Prop :=
  ∀ k n, ∑ j, X (a := a) (b := b) j (A j) k n = 0

/-- (R1)–(R4). The central cell is retained as soon as b is positive. -/
def Admissible {a b : ℕ} (A : Coeff a b) : Prop :=
  AllLevels A ∧ Hermitian A ∧ Transverse A ∧ (b = 0 → ∀ i, A i 0 0 = 0)

@[simp] theorem entry_diag {b : ℕ} (h : Fin b) (n : Lattice b) :
    entry h n n = 0 := by simp [entry]

theorem X_left {a b : ℕ} (j : Fin a) (A : ScalarArray a b)
    (k : Lattice (a + b)) (n : Lattice b) :
    X (a := a) (b := b) (Fin.castAdd b j) A k n = (k (Fin.castAdd b j) : ℂ) * A k n := by
  simp only [X, Fin.append_left, add_zero]

theorem X_right {a b : ℕ} (j : Fin b) (A : ScalarArray a b)
    (k : Lattice (a + b)) (n : Lattice b) :
    X (a := a) (b := b) (Fin.natAdd a j) A k n = (k (Fin.natAdd a j) : ℂ) * A k n +
      ∑' l : Lattice b, entry j n l * A k l := by
  simp only [X, Fin.append_right]

theorem X_periodic {a : ℕ} (j : Fin a) (A : ScalarArray a 0) (k : Lattice a)
    (n : Lattice 0) : X (a := a) (b := 0) j A k n = (k j : ℂ) * A k n :=
  X_left (a := a) (b := 0) j A k n

theorem transverse_periodic {a : ℕ} (A : Coeff a 0) :
    Transverse A ↔ ∀ k : Lattice a, ∑ j, (k j : ℂ) * A j k 0 = 0 := by
  constructor
  · intro h k
    simpa only [X_periodic] using! h k 0
  · intro h k n
    rw [Subsingleton.elim n (0 : Lattice 0)]
    simpa only [X_periodic] using! h k

end
end EmporerAllDimensions
