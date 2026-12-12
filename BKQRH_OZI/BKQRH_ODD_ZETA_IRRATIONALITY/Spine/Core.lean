import Mathlib

/-!
Shared definitions for the BKQRH conditional theorem.
The arithmetic row `k` represents the order `2 * (k + 1) + 1`.
The public endpoint below returns to the usual positive index.
-/

noncomputable section
namespace BKQ

def oddOrder (k : ℕ) : ℕ := 2 * (k + 1) + 1

def weight (k : ℕ) : ℝ := ∑' m : ℕ, ((m : ℝ) + 2)⁻¹ ^ oddOrder k

def oddValue (k : ℕ) : ℝ := 1 + weight k

/-- The arithmetic conclusion in the original positive indexing. -/
def AllOddIrrational : Prop :=
  ∀ k : ℕ, 1 ≤ k → Irrational (riemannZeta ((2 * k + 1 : ℕ) : ℂ)).re

def InStrip (s : ℂ) : Prop := 0 < s.re ∧ s.re < 1

/-- Only zeros in the open critical strip enter this predicate. -/
def BKQRH (B : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, InStrip s → B s = 0 → s.re = 1 / 2

/-- The strip formulation used in the paper. -/
def StripRH : Prop := BKQRH riemannZeta

def center : ℂ := (67 / 100 : ℂ) + (1415 / 100 : ℂ) * Complex.I

def InDisk (s : ℂ) : Prop := ‖s - center‖ ≤ 22 / 100

def blend (u : ℝ) (s : ℂ) : ℂ :=
  (1 - (u : ℂ)) * riemannZeta s + (u : ℂ) * riemannZeta (s - 1)

theorem disk_in_strip {s : ℂ} (hs : InDisk s) : InStrip s := by
  have hb := (Complex.abs_re_le_norm (s - center)).trans hs
  have hc : center.re = 67 / 100 := by norm_num [center, Complex.mul_re]
  rw [Complex.sub_re, hc, abs_le] at hb
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

@[simp] theorem blend_zero (s : ℂ) : blend 0 s = riemannZeta s := by
  simp [blend]

end BKQ
end
