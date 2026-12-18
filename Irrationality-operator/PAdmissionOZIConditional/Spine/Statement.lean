import Mathlib

noncomputable section

namespace PAdmissionOZIConditional

/-- The real odd-zeta value at index k, corresponding to ζ(2k+3). -/
def oddZetaReal (k : ℕ) : ℝ :=
  (riemannZeta ((2 * (k : ℝ) + 3 : ℝ) : ℂ)).re

abbrev OddZetaPoly := MvPolynomial ℕ ℚ

/-- Evaluation of finite rational polynomials on ζ(3), ζ(5), ... . -/
def oddZetaEval : OddZetaPoly →ₐ[ℚ] ℝ :=
  MvPolynomial.aeval oddZetaReal

/-- A polynomial is nonconstant precisely when it is not a rational constant. -/
def NonconstantObservable (p : OddZetaPoly) : Prop :=
  ¬ ∃ c : ℚ, p = MvPolynomial.C c

def IsRationalValue (x : ℝ) : Prop :=
  ∃ a : ℤ, ∃ q : ℕ, 0 < q ∧ x = (a : ℝ) / (q : ℝ)

/-- A₀: every nonconstant polynomial observable has irrational value. -/
def PolynomialObservableIrrationality : Prop :=
  ∀ p : OddZetaPoly, NonconstantObservable p →
    ¬ IsRationalValue (oddZetaEval p)

/-- A₁: every nonconstant polynomial observable has transcendental value. -/
def PolynomialObservableTranscendence : Prop :=
  ∀ p : OddZetaPoly, NonconstantObservable p →
    ¬ IsAlgebraic ℚ (oddZetaEval p)

/-- Kernel-triviality formulation of odd-zeta algebraic independence. -/
def OddZetaValueOZI : Prop :=
  ∀ p : OddZetaPoly, p ≠ 0 → oddZetaEval p ≠ 0

/-- Minimal-polynomial composition: an algebraic value of a nonconstant
polynomial observable yields a nonconstant polynomial relation among
the original odd-zeta values. -/
def MinimalPolynomialComposition : Prop :=
  ∀ p : OddZetaPoly, NonconstantObservable p →
    IsAlgebraic ℚ (oddZetaEval p) →
      ∃ q : OddZetaPoly,
        NonconstantObservable q ∧ oddZetaEval q = 0

def OddZetaAlgebraicIndependence : Prop :=
  AlgebraicIndependent ℚ oddZetaReal

/-- Minimal-polynomial composition is the algebraic receiver needed for A₀ → A₁. -/
theorem irrationality_implies_transcendence
    (hA0 : PolynomialObservableIrrationality)
    (hComp :
      ∀ p : OddZetaPoly, NonconstantObservable p →
        IsAlgebraic ℚ (oddZetaEval p) →
          ∃ q : OddZetaPoly,
            NonconstantObservable q ∧ oddZetaEval q = 0) :
    PolynomialObservableTranscendence := by
  intro p hp halg
  obtain ⟨q, hq, hqzero⟩ := hComp p hp halg
  apply hA0 q hq
  refine ⟨0, 1, by norm_num, ?_⟩
  simpa [hqzero]

/-- A₁ implies kernel-triviality, including the nonzero-constant case. -/
theorem transcendence_implies_OZI
    (hA1 : PolynomialObservableTranscendence) :
    OddZetaValueOZI := by
  classical
  intro p hp heval
  by_cases hnonconstant : NonconstantObservable p
  · apply hA1 p hnonconstant
    rw [heval]
    exact isAlgebraic_zero
  · obtain ⟨c, rfl⟩ : ∃ c : ℚ, p = MvPolynomial.C c := by
      simpa [NonconstantObservable] using hnonconstant
    have hc : c ≠ 0 := by
      intro hc
      subst c
      apply hp
      simp
    have hcR : (c : ℝ) ≠ 0 := by
      exact_mod_cast hc
    have hceval : (c : ℝ) = 0 := by
      simpa [oddZetaEval] using heval
    exact hcR hceval

/-- The polynomial-kernel criterion is the standard algebraic-independence criterion. -/
theorem oddZetaValueOZI_iff_algebraicIndependence :
    OddZetaValueOZI ↔ OddZetaAlgebraicIndependence := by
  change OddZetaValueOZI ↔ Function.Injective oddZetaEval
  constructor
  · intro h p q hpq
    by_contra hpq'
    have hne : p - q ≠ 0 := sub_ne_zero.mpr hpq'
    have heval : oddZetaEval (p - q) = 0 := by
      simp [map_sub, hpq]
    exact (h (p - q) hne) heval
  · intro h p hp heval
    have hpzero : p = 0 := h (by simpa using heval)
    exact hp hpzero

end PAdmissionOZIConditional
