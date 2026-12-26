import Mathlib

/-! R07, revision 7. The arithmetic grid is independent of the lift hypothesis. -/

set_option autoImplicit false
noncomputable section

namespace R07GL2.GoodGrid

open scoped BigOperators
open Filter

def cutoff (n : ℕ) : ℕ := 2 ^ (n + 1)

def mesh (n k : ℕ) : ℝ := (k : ℝ) / (2 : ℝ)^n

def OnGrid (n k : ℕ) : Prop := 2^n ≤ n * k ∧ 4 * k ≤ 2^n

def gate (n : ℕ) : ℝ := (3 / 4 : ℝ)^n

theorem gate_pos (n : ℕ) : 0 < gate n := by
  unfold gate
  positivity

/-- The arithmetic input b is indexed by the rational integer norm. -/
def riesz (p Y : ℕ) (b : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 Y, b m * (m : ℝ)^t * (1 - (m : ℝ) / (Y : ℝ))^p

/-- The pole contribution cancels before any estimate. -/
def contrast (p n : ℕ) (b : ℕ → ℝ) (t : ℝ) : ℝ :=
  (2 : ℝ)^(1+t) * riesz p (2^n) b t - riesz p (cutoff n) b t

theorem cancel_main (p n : ℕ) (b : ℕ → ℝ) (t main value e₁ e₂ : ℝ)
    (h₁ : riesz p (2^n) b t = main + value + e₁)
    (h₂ : riesz p (cutoff n) b t = (2 : ℝ)^(1+t) * main + value + e₂) :
    contrast p n b t =
      ((2 : ℝ)^(1+t) - 1) * value + ((2 : ℝ)^(1+t) * e₁ - e₂) := by
  unfold contrast
  rw [h₁, h₂]
  ring

def Pass (A : ℕ → ℝ → ℝ) (n : ℕ) : Prop :=
  4 ≤ n ∧ ∀ k ∈ Finset.range (2^n + 1), OnGrid n k → gate n < |A n (mesh n k)|

open scoped Classical

def failures (A : ℕ → ℝ → ℝ) (n : ℕ) : Finset ℕ :=
  (Finset.range (2^n + 1)).filter fun k =>
    OnGrid n k ∧ |A n (mesh n k)| ≤ gate n

theorem pass_iff_count (A : ℕ → ℝ → ℝ) (n : ℕ) :
    Pass A n ↔ 4 ≤ n ∧ (failures A n).card = 0 := by
  rw [Finset.card_eq_zero]
  constructor
  · rintro ⟨hn, ok⟩
    refine ⟨hn, ?_⟩
    apply Finset.ext
    intro k
    constructor
    · intro hk
      unfold failures at hk
      obtain ⟨hr, hg, hsmall⟩ := Finset.mem_filter.mp hk
      exact False.elim ((ok k hr hg).not_ge hsmall)
    · intro hk
      simp at hk
  · rintro ⟨hn, hzero⟩
    refine ⟨hn, ?_⟩
    intro k hr hg
    by_contra! hsmall
    have hm : k ∈ failures A n := by
      unfold failures
      exact Finset.mem_filter.mpr ⟨hr, hg, hsmall⟩
    rw [hzero] at hm
    simp at hm

def Cofinal (A : ℕ → ℝ → ℝ) : Prop := ∀ M : ℕ, ∃ n ≥ M, Pass A n

end R07GL2.GoodGrid
end
