import URHConditional.main
import Mathlib

set_option autoImplicit false
noncomputable section
namespace URHConditional.RRHerglotzFrontier

open MeasureTheory Filter
open scoped BigOperators

/- Shared row hypotheses. The original Code, grid, Pass and PartA are imported. -/
structure Input where
  code : Code
  d : ℕ
  a : ℕ → ℝ
  pos : 1 ≤ d
  biasBound : d ≤ code.bias
  growth : ∀ n : ℕ, 2 ≤ n → |a n| ≤ (d : ℝ) * n
  rounding : ∀ m n : ℕ, 2 ≤ n → n ≤ m →
    |(code.digit m n : ℝ) - (m : ℝ)^4 * a n| ≤ 1

def Late (L : Input) : Prop :=
  ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧ Pass L.code m

def eligible (L : Input) (m : ℕ) : Prop := max 2 L.d ≤ m

def harmonicC (s : ℂ) : ℂ :=
  ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + 1 + s))

def signal (L : Input) (s : ℂ) : ℂ :=
  (L.code.bias : ℂ) * harmonicC s + (L.code.pole : ℂ) / (s - 1) -
    ∑' n : ℕ, (L.a (n+2) : ℂ) *
      Complex.exp (-s * (Real.log ((n : ℝ)+2) : ℂ))

def axis (L : Input) (s : ℝ) : ℝ := (signal L (s : ℂ)).re
def shift (i : ℕ) : ℝ := 11/2 + (i : ℝ)
def exactGrid (L : Input) (i j : ℕ) : ℝ :=
  (axis L (6+i) + axis L (6+j)) / (shift i + shift j)

def PositiveExtension (L : Input) (A : ℝ) : Prop :=
  ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {s : ℂ | 1/2 < s.re} ∧
    (∀ s : ℂ, 2 < s.re → g s = signal L s + (A : ℂ)) ∧
    (∀ s : ℂ, 1/2 < s.re → 0 ≤ (g s).re)

def normSq {m : ℕ} (x : Fin m → ℝ) : ℝ := ∑ i, (x i)^2

def realGrid (c : Code) (m : ℕ) (i j : ℕ) : ℝ := (grid c m i j : ℝ)

def extendedScore (c : Code) {s : ℕ} (u : Fin s → ℤ) (M : ℕ) : ℚ :=
  ∑ i : Fin s, ∑ j : Fin s, (u i : ℚ) * grid c M i.val j.val * (u j : ℚ)

def Mixed {s : ℕ} (u : Fin s → ℤ) : Prop :=
  (∃ i, 0 < u i) ∧ (∃ j, u j < 0)

def maxLevel (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  (Finset.range (N+1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ f

def width : ℝ := 11 / Real.pi
def lam : ℝ := 2 * width
def sechR (x : ℝ) : ℝ := 1 / Real.cosh x
def tanhR (x : ℝ) : ℝ := Real.sinh x / Real.cosh x
def invTanh (x : ℝ) : ℝ := Real.log ((1+x)/(1-x)) / 2

end URHConditional.RRHerglotzFrontier
end
