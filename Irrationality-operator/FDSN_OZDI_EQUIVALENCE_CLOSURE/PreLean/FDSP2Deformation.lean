import FDSP2_HYPERTRANSCENDENCE.Spine.Realization
import FDSP2_HYPERTRANSCENDENCE.Spine.Mixed
import FDSP2_HYPERTRANSCENDENCE.Spine.Weight

/-!
# FDSP2 deformation audit for the OZDI slice

The OZDI-shaped FDSP2 slice fixes:
  h = 2*k+3, m = derivative order, l = 0.

Its coefficient is the ordinary logarithmic Dirichlet coefficient
multiplied by A(t/n^2). This file records that exact formula and
the boundary condition needed as t tends to zero.
-/

noncomputable section

namespace FDSNOZDIFaithfulSpecialization

open NumberTheory.Frontdoor
open NumberTheory.FrontdoorSpecialisation2.Hyper
open scoped NumberTheory.FrontdoorSpecialisation2.Hyper

def ozdiOddShift (k : ℕ) : ℂ :=
  ((2 * k + 3 : ℕ) : ℂ)

def zetaRowCoefficient (k m n : ℕ) : ℂ :=
  if n = 0 then 0 else
    (-Complex.log (n : ℂ)) ^ m *
      (n : ℂ) ^ (-ozdiOddShift k)

/-- Exact coefficient of the selected FDSP2 jet. The deformation
factor A(t/n²) remains present for every positive t. -/
def fdsp2SliceCoefficient
    (b : ℕ) (c : ℕ → ℕ) (k m : ℕ) (t : ℂ) (n : ℕ) : ℂ :=
  mixedCoeff (weightFunction b c) (ozdiOddShift k) t m 0 n

theorem fdsp2SliceCoefficient_eq_deformedZetaRow
    (b : ℕ) (c : ℕ → ℕ) (k m : ℕ) (t : ℂ)
    (n : ℕ) (hn : n ≠ 0) :
    fdsp2SliceCoefficient b c k m t n =
      weightFunction b c (t / (n : ℂ)^2) *
        zetaRowCoefficient k m n := by
  rw [fdsp2SliceCoefficient, mixedCoeff_of_ne_zero
    (weightFunction b c) (ozdiOddShift k) t m 0 hn]
  simp [zetaRowCoefficient, ozdiOddShift, hn]
  ring_nf

/-- Boundary specialization needed to remove the FDSP2 deformation
at t=0. This coefficient-level limit is distinct from faithful
specialization of polynomial relations. -/
def FDSP2CoefficientBoundaryLimit
    (b : ℕ) (c : ℕ → ℕ) : Prop :=
  ∀ (k m n : ℕ), n ≠ 0 →
    Filter.Tendsto
      (fun t : ℝ =>
        fdsp2SliceCoefficient b c k m t n)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (weightFunction b c 0 * zetaRowCoefficient k m n))

/-- The remaining point-specialization obstruction: even if every
coefficient converges to the zeta coefficient as t tends to zero,
no new rational polynomial relation may appear at the boundary
point. This is stronger than pointwise coefficient convergence. -/
def FDSP2NoExceptionalBoundaryRelation
    (f₀ : ℕ × ℕ → RightGerm) (x : ℕ × ℕ → ℂ) : Prop :=
  ∀ P : MvPolynomial (ℕ × ℕ) ℂ,
    MvPolynomial.aeval x P = 0 →
      MvPolynomial.aeval f₀ P = 0

/-- Arithmetic coefficient row whose Dirichlet series is the
ordinary odd-zeta derivative row. The n=1 term is retained; for
m=0 it contributes the usual leading 1. -/
def zetaRowArithmeticFunction (k m : ℕ) : ArithmeticFunction ℂ :=
  ⟨zetaRowCoefficient k m, by simp [zetaRowCoefficient]⟩

/-- Right-half-plane germ of the classical odd-zeta derivative row. -/
def zetaRowGermFamily (i : ℕ × ℕ) : RightGerm :=
  series (zetaRowArithmeticFunction i.1 i.2)

/-- Convergence domain required to invoke FDSP2's polynomial
relation-reflection theorem for the classical zeta rows. -/
def ZetaRowsConvergeRight : Prop :=
  ∀ i : ℕ × ℕ, ConvergesRight (zetaRowArithmeticFunction i.1 i.2)

/-- Full boundary-faithfulness condition for removing the
positive FDSP2 deformation and identifying the limiting germ family
with the numerical odd-zeta derivative family. -/
def FDSP2BoundaryFaithfulSpecialization
    (b : ℕ) (c : ℕ → ℕ)
    (x : ℕ × ℕ → ℂ) : Prop :=
  ZetaRowsConvergeRight ∧
  FDSP2CoefficientBoundaryLimit b c ∧
  (∀ P : MvPolynomial (ℕ × ℕ) ℂ,
    (MvPolynomial.aeval zetaRowGermFamily P = 0) ↔
      (MvPolynomial.aeval x P = 0))

end FDSNOZDIFaithfulSpecialization
