import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Integral rows of the two dimension transfers

The first index counts steps of size two. The second runs over input
Laguerre modes. Arithmetic reduction is performed only after the rows
have been constructed over the natural numbers.
-/

set_option autoImplicit false

namespace EmporerAllDimensions.DimensionFractal

private def nextRow (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | b + 1 => nextRow f b + f (b + 1) + f b

/-- Fixed output basis, first harmonic input. -/
def del : ℕ → ℕ → ℕ
  | 0 => fun _ => 1
  | a + 1 => nextRow (del a)

@[simp] theorem del_zero_left (b : ℕ) : del 0 b = 1 := rfl

@[simp] theorem del_zero_right (a : ℕ) : del a 0 = 1 := by
  cases a <;> rfl

theorem del_succ_succ (a b : ℕ) :
    del (a+1) (b+1) = del (a+1) b + del a (b+1) + del a b := rfl

/-- Moving output basis, reduced modulo three. -/
def P (a b : ℕ) : ZMod 3 := (Nat.choose a b : ZMod 3)

/-- Fixed output basis, reduced modulo three. -/
def D (a b : ℕ) : ZMod 3 := (del a b : ZMod 3)

@[simp] theorem D_zero_left (b : ℕ) : D 0 b = 1 := by simp [D]

@[simp] theorem D_zero_right (a : ℕ) : D a 0 = 1 := by simp [D]

theorem D_succ_succ (a b : ℕ) :
    D (a+1) (b+1) = D (a+1) b + D a (b+1) + D a b := by
  simp only [D, del_succ_succ, Nat.cast_add]

end EmporerAllDimensions.DimensionFractal
