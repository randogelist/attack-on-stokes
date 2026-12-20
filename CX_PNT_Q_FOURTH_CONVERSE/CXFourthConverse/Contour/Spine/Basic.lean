import CXFourthConverse.Analytic.Spine.Shift
import Development.AbelianVarietyTheory.Proofs.GlobalInterpolation.AnalyticAtDslope
import Development.AbelianVarietyTheory.Proofs.GlobalInterpolation.ExistsBoundRight

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp.Contour

open RHRed.Box

def zD (s : ℂ) : ℂ := deriv riemannZeta s / riemannZeta s
def symD (s : ℂ) : ℂ := zD s + zD (1-s)
def left (k : ℕ) : ℝ := -2*(k:ℝ)-1/2
def triv (j : ℕ) : ℂ := -2*((j:ℂ)+1)
def strip (T : ℝ) (hT : 2 ≤ T) := (zeros_finite hT).toFinset
def trivialSet (k : ℕ) : Finset ℂ := (Finset.range k).image triv
def poles (k : ℕ) (T : ℝ) (hT : 2 ≤ T) : Finset ℂ :=
  insert 1 (insert 0 (insert (-1) (strip T hT ∪ trivialSet k)))
def integrand (n : ℕ) (s : ℂ) : ℂ := -zD s * (n:ℂ)^(s+1) / s / (s+1)
def zeroTerm (n : ℕ) (z : ℂ) : ℂ :=
  (mult z : ℂ) * (((n:ℂ)^(z+1) / z) / (z+1))
def residue (n : ℕ) (p : ℂ) : ℂ :=
  if p = 1 then (n:ℂ)^2/2 else if p = 0 then -zD 0 * n else
    if p = -1 then zD (-1) else -zeroTerm n p

def hor (n k : ℕ) (t : ℝ) : ℂ :=
  ∫ x in (left k)..2, integrand n ((x:ℂ)+(t:ℂ)*Complex.I)
def ver (n : ℕ) (x T : ℝ) : ℂ :=
  ∫ t in (-T)..T, integrand n ((x:ℂ)+(t:ℂ)*Complex.I)

def sideFree (T : ℝ) : Prop :=
  ∀ s : ℂ, -(1/2:ℝ) ≤ s.re → s.re ≤ 3 → |s.im| = T → riemannZeta s ≠ 0

def horizontal (k : ℕ) (T : ℝ) (s : ℂ) : Prop :=
  left k ≤ s.re ∧ s.re ≤ 2 ∧ |s.im| = T
def western (k : ℕ) (T : ℝ) (s : ℂ) : Prop :=
  s.re = left k ∧ |s.im| ≤ T

theorem principal_eq : DirichletCharacter.LFunction RHRed.Box.principal = riemannZeta := by
  funext z
  simp only [DirichletCharacter.LFunction_modOne_eq]

end Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp.Contour
end
