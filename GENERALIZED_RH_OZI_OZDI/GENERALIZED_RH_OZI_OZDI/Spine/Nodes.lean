import Mathlib
namespace GeneralizedRHOdd
noncomputable section
def jet (i : ℕ × ℕ) : ℂ := iteratedDeriv i.2 riemannZeta (2 * (i.1 : ℂ) + 3)
def OZI : Prop := ∀ k : ℕ, ∀ q : ℚ, jet (k, 0) ≠ (q : ℂ)
def OZDI : Prop := AlgebraicIndependent ℚ jet
def RHType (F : ℂ → ℂ) : Prop := ∀ s, F s = 0 → s.re = 1/2
def receiver (a : ℝ) (n : ℕ) (s : ℂ) : ℂ := (s - 1/2)^2 + (a : ℂ)^2 - (1 / (n : ℂ))^2
def PositiveForms (a : ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ A B : ℤ, 0 < (A : ℝ)*a+B ∧ (A : ℝ)*a+B < ε
structure MomentRepresentation (h : ℕ) (a : ℝ) where
  gram : Matrix (Fin h) (Fin h) ℝ
  direction : Matrix (Fin h) (Fin h) ℚ
  remainder : Matrix (Fin h) (Fin h) ℚ
  identity : ∀ i j, gram i j = a * (direction i j : ℝ) + (remainder i j : ℝ)
abbrev Probe := MvPolynomial (ℕ × ℕ) ℚ
def probeValue (P : Probe) : ℂ := MvPolynomial.aeval jet P
end
end GeneralizedRHOdd
