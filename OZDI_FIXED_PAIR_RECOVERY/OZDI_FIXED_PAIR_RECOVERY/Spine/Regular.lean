import OZDI_FIXED_PAIR_RECOVERY.Spine.Descent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Tauto

/-! The two sides of the reflection identity after clearing the tangent
denominator. They are used only off a finite exceptional set. -/

noncomputable section
namespace OZDI.FixedPair
open Polynomial Filter
open scoped Topology

def plusBranch (k : ℕ) (U : Polynomial ℂ) (z : ℂ) : ℂ :=
  riemannZeta (2 * (k : ℂ) + 1 - z) + U.eval z
def minusBranch (k : ℕ) (V : Polynomial ℂ) (z : ℂ) : ℂ :=
  riemannZeta (-(2 * (k : ℂ)) + z) / z + V.eval z

def lhs (k : ℕ) (V : Polynomial ℂ) (l z : ℂ) : ℂ :=
  (l * (z / 2)) * (minusBranch k V z * minusBranch k V (-z)) * Complex.cos (z / 2 * l)

def rhs (k : ℕ) (U P : Polynomial ℂ) (l z : ℂ) : ℂ :=
  P.eval z * plusBranch k U z * plusBranch k U (-z) * Complex.sin (z / 2 * l)

/-- Local analytic obligation. In the paper P(z) is the conjugate of
G² times the product of (1 - z²/j²) for 1 ≤ j ≤ 2k. -/
def ReflectionGerm (k : ℕ) : Prop :=
  ∀ (σ : ℂ ≃+* ℂ) (U V : Polynomial ℂ), Changes σ (A k) U → Changes σ (B k) V →
    ∃ P : Polynomial ℂ, P ≠ 0 ∧
      lhs k V (σ (Real.pi : ℂ)) =ᶠ[𝓝[≠] (0 : ℂ)] rhs k U P (σ (Real.pi : ℂ))

def singular (k : ℕ) : Finset ℂ :=
  {0, 2 * (k : ℂ), -(2 * (k : ℂ)), 2 * (k : ℂ) + 1, -(2 * (k : ℂ) + 1)}

theorem regular (k : ℕ) (U V P : Polynomial ℂ) (l : ℂ) :
    DifferentiableOn ℂ (lhs k V l) (↑(singular k) : Set ℂ)ᶜ ∧
    DifferentiableOn ℂ (rhs k U P l) (↑(singular k) : Set ℂ)ᶜ := by
  have hp (z : ℂ) (hz : z ∉ singular k) :
      DifferentiableAt ℂ (plusBranch k U) z ∧ DifferentiableAt ℂ (minusBranch k V) z := by
    simp only [singular, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    have h₁ : 2 * (k : ℂ) + 1 - z ≠ 1 := by
      intro h
      apply hz.2.1
      linear_combination -h
    have h₂ : -(2 * (k : ℂ)) + z ≠ 1 := by
      intro h
      apply hz.2.2.2.1
      linear_combination h
    have df : DifferentiableAt ℂ (fun w : ℂ => 2 * (k : ℂ) + 1 - w) z := by fun_prop
    have dg : DifferentiableAt ℂ (fun w : ℂ => -(2 * (k : ℂ)) + w) z := by fun_prop
    exact ⟨((differentiableAt_riemannZeta h₁).comp z df).add (U.differentiableAt),
      (((differentiableAt_riemannZeta h₂).comp z dg).div (differentiableAt_id (𝕜 := ℂ) (x := z)) hz.1).add
        (V.differentiableAt)⟩
  have hneg (z : ℂ) (hz : z ∉ singular k) : -z ∉ singular k := by
    simp only [singular, Finset.mem_insert, Finset.mem_singleton, not_or, neg_zero,
      neg_inj, neg_eq_iff_eq_neg, neg_neg] at hz ⊢
    tauto
  constructor
  · intro z hz
    have hm := (hp z hz).2
    have hn := (hp (-z) (hneg z hz)).2.comp z (differentiableAt_id (𝕜 := ℂ) (x := z)).neg
    have h₀ : DifferentiableAt ℂ (fun w : ℂ => l * (w / 2)) z := by fun_prop
    have h₃ : DifferentiableAt ℂ (fun w : ℂ => Complex.cos (w / 2 * l)) z := by fun_prop
    exact ((h₀.mul (hm.mul hn)).mul h₃).differentiableWithinAt
  · intro z hz
    have hm := (hp z hz).1
    have hn := (hp (-z) (hneg z hz)).1.comp z (differentiableAt_id (𝕜 := ℂ) (x := z)).neg
    have h₃ : DifferentiableAt ℂ (fun w : ℂ => Complex.sin (w / 2 * l)) z := by fun_prop
    exact ((((P.differentiableAt).mul hm).mul hn).mul h₃).differentiableWithinAt

end OZDI.FixedPair
