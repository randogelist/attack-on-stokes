import PengCore
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The two-variable Fourier certificate for Peng's problem.
Rows carry the weight and the two real frequencies. The interpolation
function is used only on the open interval (1,∞). -/
noncomputable section
namespace Peng.Fourier
open Finset

abbrev Rows := List (ℝ × ℝ × ℝ)

def S (rows : Rows) (t s : ℝ) : ℝ :=
  (rows.map (fun w => w.1 * Real.cos (w.2.1*t + w.2.2*s))).sum

def F (rows : Rows) (t s : ℝ) : ℝ := Real.exp (-2*s^2/9)*S rows t s

def scale : ℝ := 200069/200000

theorem scale_pos : 0 < scale := by norm_num [scale]

def demandSq (r : ℝ) := (1+1/r+1/r^2)^2/(scale^2*(1+1/r))

def Test (rows : Rows) (h : ℝ → ℝ) (r z : ℝ) : Prop :=
  demandSq r ≤ (h r + 2*z^2 - 4*z*F rows (Real.log r) (Real.log (r*z))) *
    ((2-h (1+r))+(2-h (1+1/r))/(r^3*z^2))

/-- The diagonal reserve is handled separately, using the full outgoing
allocation at ratio one. -/
def Diagonal (rows : Rows) (h : ℝ → ℝ) : Prop :=
  demandSq 1 ≤ 8*(2-h 2)*(1-F rows 0 0-406/1000)

/-- This equals (n xₙ)^(3/2) for nonnegative input. -/
def mass (x : ℕ → ℝ) (n : ℕ) := Real.sqrt (x n) * v x n

def coord (x : ℕ → ℝ) (n : ℕ) := -Real.log (y x n) / 2

def corr (rows : Rows) (x : ℕ → ℝ) (a b : ℕ) : ℝ :=
  mass x a * mass x b * F rows (Real.log b - Real.log a) (coord x b - coord x a)

def P (rows : Rows) (N : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, corr rows x a b

theorem F_neg (rows : Rows) (t s : ℝ) : F rows (-t) (-s) = F rows t s := by
  unfold F S
  simp only [neg_sq,mul_neg,← neg_add,Real.cos_neg]

theorem corr_swap (rows : Rows) (x : ℕ → ℝ) (a b : ℕ) :
    corr rows x b a = corr rows x a b := by
  unfold corr
  rw [← neg_sub (Real.log b), ← neg_sub (coord x b), F_neg, mul_comm (mass x b)]

theorem mass_sq {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (n : ℕ) :
    (mass x n)^2 = (y x n)^3 := by
  unfold mass y
  rw [mul_pow,Real.sq_sqrt (hx _),v_sq]
  ring

end Peng.Fourier
