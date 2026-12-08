import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_PARAMETER_ADMISSION.SUB_PACKAGE_MAIN
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_RELATIVE_DIRICHLET_ASYMPTOTIC.SUB_PACKAGE_MAIN
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Set.Countable

/-! Prepared conditional construction; no native verification is claimed. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

abbrev FullCode (b : ℕ) := FrontdoorCode b 1
abbrev ComplexPolynomial := MvPolynomial DirichletLIndex ℂ

def prefixAgree {b : ℕ} (J : ℕ) (c d : FullCode b) : Prop :=
  ∀ j : ℕ, j < J → c.val j = d.val j

def firstDifference {b : ℕ} (j : ℕ) (c d : FullCode b) : Prop :=
  prefixAgree j c d ∧ c.val j ≠ d.val j

theorem exists_firstDifference {b : ℕ} (c d : FullCode b) (hne : d ≠ c) :
    ∃ j : ℕ, firstDifference j c d := by
  classical
  have hex : ∃ j : ℕ, c.val j ≠ d.val j := by
    by_contra h
    apply hne
    apply Subtype.ext
    funext j
    by_contra hj
    exact h ⟨j, fun he => hj he.symm⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  intro k hk
  by_contra h
  exact (Nat.not_lt_of_ge (Nat.find_min' hex h)) hk

def polynomialReadout {b : ℕ} (P : ComplexPolynomial) (c : FullCode b) : ℂ :=
  MvPolynomial.eval (dirichletLSeries b 1 c) P

def zeroFiber (b : ℕ) (P : ComplexPolynomial) : Set (FullCode b) :=
  {c | polynomialReadout P c = 0}

def regularZeros (b : ℕ) (P : ComplexPolynomial) : Set (FullCode b) :=
  {c | polynomialReadout P c = 0 ∧
    ∃ i : DirichletLIndex, polynomialReadout (MvPolynomial.pderiv i P) c ≠ 0}

/-- The gradient is genuinely finitely supported, not an arbitrary sequence. -/
def polynomialGradient {b : ℕ} (P : ComplexPolynomial) (c : FullCode b) :
    DirichletLIndex →₀ ℂ := by
  classical
  exact Finsupp.onFinset P.vars
    (fun i => polynomialReadout (MvPolynomial.pderiv i P) c) (by
      intro i hi
      by_contra hn
      apply hi
      simp [polynomialReadout, MvPolynomial.pderiv_eq_zero_of_notMem_vars hn])

theorem polynomialGradient_apply {b : ℕ} (P : ComplexPolynomial)
    (c : FullCode b) (i : DirichletLIndex) :
    polynomialGradient P c i = polynomialReadout (MvPolynomial.pderiv i P) c := by
  classical
  rfl

theorem polynomialGradient_ne_zero {b : ℕ} {P : ComplexPolynomial}
    {c : FullCode b} (hc : c ∈ regularZeros b P) :
    polynomialGradient P c ≠ 0 := by
  obtain ⟨i, hi⟩ := hc.2
  intro h
  apply hi
  simpa [h] using (polynomialGradient_apply P c i).symm

def digitScale {b : ℕ} (j : ℕ) (c d : FullCode b) : ℝ :=
  |(d.val j : ℝ) - (c.val j : ℝ)| /
    (NumberTheory.Frontdoor.denom b (j + 1) : ℝ)

def linearDelta {b : ℕ} (g : DirichletLIndex →₀ ℂ) (c d : FullCode b) : ℂ :=
  g.sum (fun i z => z * (dirichletLSeries b 1 d i - dirichletLSeries b 1 c i))

def dominanceScale {b : ℕ} (a : ℝ) (N j : ℕ) (c d : FullCode b) : ℝ :=
  a * digitScale j c d / (N : ℝ)^(2*(j+1))

end NumberTheory.FrontdoorSpecialisation2.Kings
