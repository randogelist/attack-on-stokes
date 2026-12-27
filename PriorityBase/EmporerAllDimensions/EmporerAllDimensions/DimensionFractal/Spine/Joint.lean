import EmporerAllDimensions.DimensionFractal.Spine.Pascal
import EmporerAllDimensions.DimensionFractal.Spine.Delannoy

/-!
# The product of the two dimension transfers modulo three

J is formed from the original entries. The five retained digits and the
absence of a negative state in J are conclusions of the digit laws.
-/

set_option autoImplicit false

namespace EmporerAllDimensions.DimensionFractal

abbrev Array3 := ℕ → ℕ → ZMod 3

def Digital (F : Array3) : Prop :=
  ∀ (a b : ℕ) (i j : Fin 3),
    F (3*a+i.val) (3*b+j.val) = F a b * F i.val j.val

def J (a b : ℕ) : ZMod 3 := P a b * D a b

theorem J_ternary (a b : ℕ) (i j : Fin 3) :
    J (3*a+i.val) (3*b+j.val) = J a b * J i.val j.val := by
  unfold J
  rw [P_ternary, D_ternary, mul_mul_mul_comm]

theorem J_digit (i j : Fin 3) :
    J i.val j.val = if j.val = 0 ∨ i.val = 2 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> decide

def low (m : ℕ) : Fin 3 := ⟨m % 3, by omega⟩

theorem joinLow (m : ℕ) : 3 * (m / 3) + (low m).val = m := by
  change 3 * (m / 3) + m % 3 = m
  omega

theorem Digital.peel {F : Array3} (h : Digital F) (a b : ℕ) :
    F a b = F (a/3) (b/3) * F (low a).val (low b).val := by
  have t := h (a/3) (b/3) (low a) (low b)
  rw [joinLow, joinLow] at t
  exact t

theorem J_step (a b : ℕ) :
    J a b = if b % 3 = 0 ∨ a % 3 = 2 then J (a/3) (b/3) else 0 := by
  have h : Digital J := J_ternary
  rw [h.peel a b, J_digit]
  simp only [low]
  split <;> simp [*]

theorem J_binary (a b : ℕ) : J a b = 0 ∨ J a b = 1 := by
  suffices ∀ r x y : ℕ, x + y ≤ r → J x y = 0 ∨ J x y = 1 from
    this (a+b) a b le_rfl
  intro r
  induction r with
  | zero =>
    intro x y h
    obtain rfl : x = 0 := by omega
    obtain rfl : y = 0 := by omega
    decide
  | succ r ih =>
    intro x y h
    rw [J_step]
    split
    · exact ih (x/3) (y/3) (by omega)
    · exact Or.inl rfl

theorem J_idempotent (a b : ℕ) : J a b * J a b = J a b := by
  rcases J_binary a b with h | h <;> simp [h]

/-- A support indicator with values in the ordinary natural numbers. -/
def hit (x : ZMod 3) : ℕ := if x = 0 then 0 else 1

theorem hit_mul (x y : ZMod 3) : hit (x*y) = hit x * hit y := by
  fin_cases x <;> fin_cases y <;> decide

theorem J_support (a b : ℕ) : hit (J a b) = hit (P a b) * hit (D a b) :=
  hit_mul _ _

theorem J_one_iff (a b : ℕ) : J a b = 1 ↔ P a b ≠ 0 ∧ D a b ≠ 0 := by
  constructor
  · intro h
    constructor
    · intro hz
      simp [J, hz] at h
    · intro hz
      simp [J, hz] at h
  · rintro ⟨hp, hd⟩
    rcases J_binary a b with h | h
    · have h' := J_support a b
      simp [h, hit, hp, hd] at h'
    · exact h

end EmporerAllDimensions.DimensionFractal
