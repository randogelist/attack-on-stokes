import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat

/-! Arithmetic data. All entries use rationals or integers. -/
set_option autoImplicit false

namespace URHConditional

structure Code where
  bias : ℕ
  pole : ℕ
  digit : ℕ → ℕ → ℤ

def harmonic (s : ℕ) : ℚ :=
  ∑ r ∈ Finset.Icc 1 s, 1 / (r : ℚ)

/-- Each coefficient is coded at scale m^4. Divisors are positive in the sum.
Integer division is Euclidean, including on negative numerators. -/
def word (c : Code) (m i : ℕ) : ℤ :=
  ⌊(m : ℚ)^4 * c.bias * harmonic (6+i)⌋ +
    ⌊(m : ℚ)^4 * c.pole / (5+(i : ℚ))⌋ -
    ∑ r ∈ Finset.Icc 2 m, c.digit m r / (r : ℤ)^(6+i)

def sample (c : Code) (m i : ℕ) : ℚ :=
  (word c m i : ℚ) / (m : ℚ)^4

def grid (c : Code) (m i j : ℕ) : ℚ :=
  (sample c m i + sample c m j) / (11+(i : ℚ)+(j : ℚ)) +
    if i = j then ((m : ℚ)⁻¹)^2 else 0

/-- A rational LDLᵀ certificate with unit lower triangular L and positive pivots. -/
def Pass (c : Code) (m : ℕ) : Prop :=
  0 < m ∧ ∃ (L : Fin m → Fin m → ℚ) (D : Fin m → ℚ),
    (∀ k, L k k = 1) ∧ (∀ i j, i < j → L i j = 0) ∧
    (∀ k, 0 < D k) ∧
    ∀ i j : Fin m, grid c m i.val j.val =
      ∑ k : Fin m, D k * L i k * L j k

def CX_PICK {I : Type} (C : I → Code) : Prop :=
  ∀ i (m₀ : ℕ), ∃ m : ℕ, m₀ ≤ m ∧ Pass (C i) m

end URHConditional
