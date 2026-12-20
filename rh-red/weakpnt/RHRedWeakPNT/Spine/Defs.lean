import Mathlib

/-! Common conventions. The cutoff is inclusive. A single physical scale x
works simultaneously for all the exponents and all the reduced residues. -/

noncomputable section
namespace RHRedWeakPNT
open Finset Filter ArithmeticFunction

def psiAP (q a : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, if n % q = a then Λ n else 0

def thetaAP (q a : ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ (Iic ⌊x⌋₊).filter Nat.Prime, if p % q = a then Real.log p else 0

def twist {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, (Λ n : ℂ) * χ (n : ZMod q)

def UniformAP (f : ℕ → ℕ → ℝ → ℝ) (M A : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop, ∀ k : ℕ, 2 ≤ k →
    ((M ^ k : ℕ) : ℝ) ≤ Real.log x ^ A →
    ∀ a : ℕ, a.Coprime M → a < M ^ k →
      |((M ^ k).totient : ℝ) * f (M ^ k) a x - x| ≤ ε * x

def TwistedSaving : Prop :=
  ∀ A D : ℕ, ∀ᶠ x : ℝ in atTop, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    (q : ℝ) ≤ Real.log x ^ A → χ ^ 2 ≠ 1 → ‖twist χ x‖ ≤ x / Real.log x ^ D

end RHRedWeakPNT
