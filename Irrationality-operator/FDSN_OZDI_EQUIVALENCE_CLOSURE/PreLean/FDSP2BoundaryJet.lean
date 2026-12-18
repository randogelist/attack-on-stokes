import FDSP2_HYPERTRANSCENDENCE.Spine.Weight
import FDSP2_HYPERTRANSCENDENCE.Spine.Realization

/-!
# FDSP2 boundary jets and exact odd-zeta coefficients

The positive-t Jet label used by the existing FDSP2 theorem excludes
t=0. Nevertheless, the mixed coefficient formula has a natural
boundary specialization at t=0.

At t=0, the l-th inner derivative contributes A^(l)(0)/n^(2l).
Since A^(l)(0)=l! * coeff_l and coeff_l>0, fixing h=3 and taking
l=k produces exactly a nonzero scalar multiple of the Dirichlet
coefficient of ζ^(m)(2k+3).

This removes the positive-t weight deformation at the coefficient
level. It does NOT by itself transfer algebraic independence of
right-half-plane germs to numerical values at s=0.
-/

noncomputable section

namespace FDSNOZDIFaithfulSpecialization

open NumberTheory.Frontdoor
open NumberTheory.FrontdoorSpecialisation2.Hyper

/-- Boundary version of a mixed FDSP2 jet label. Unlike the
positive-t Jet, it allows the deformation parameter to equal zero. -/
structure BoundaryJet where
  m : ℕ
  l : ℕ

/-- Coefficient of the boundary mixed jet with argument shift h=3. -/
def boundaryOddJetCoefficient
    (b : ℕ) (c : ℕ → ℕ) (j : BoundaryJet) (n : ℕ) : ℂ :=
  if n = 0 then 0 else
    (-Complex.log (n : ℂ)) ^ j.m *
      (iteratedDeriv j.l (weightFunction b c) 0 /
        ((n : ℂ) ^ 2) ^ j.l) *
      (n : ℂ) ^ (-3)

/-- The ordinary Dirichlet coefficient of ζ^(m)(2k+3). -/
def oddZetaDirichletCoefficient (k m n : ℕ) : ℂ :=
  if n = 0 then 0 else
    (-Complex.log (n : ℂ)) ^ m /
      (n : ℂ) ^ (2*k+3)

/-- The nonzero diagonal scalar contributed by the l-th derivative
of the FDSP2 entire weight at the origin. -/
def boundaryDiagonalScalar (b : ℕ) (c : ℕ → ℕ) (k : ℕ) : ℂ :=
  (k.factorial : ℂ) * (coeff b c k : ℂ)

/-- Exact coefficient-level specialization: the boundary jet with
m logarithmic derivatives and l=k is the ordinary odd-zeta
Dirichlet row multiplied by the nonzero diagonal scalar. -/
theorem boundaryOddJetCoefficient_eq_scaled_zetaRow
    (b : ℕ) (σ : ℝ) (c : ℕ → ℕ) (hb : 2 ≤ b) (hc : Admissible b σ c)
    (k m n : ℕ) (hn : n ≠ 0) :
    boundaryOddJetCoefficient b c ⟨m,k⟩ n =
      boundaryDiagonalScalar b c k *
        oddZetaDirichletCoefficient k m n := by
  rw [boundaryOddJetCoefficient, oddZetaDirichletCoefficient,
    boundaryDiagonalScalar, if_neg hn,
    weight_iteratedDeriv_zero hb hc k]
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  field_simp
  ring

/-- The diagonal scalar is nonzero for every admissible FDSP2 code. -/
theorem boundaryDiagonalScalar_ne_zero
    (b : ℕ) (σ : ℝ) (c : ℕ → ℕ) (hb : 2 ≤ b) (hc : Admissible b σ c)
    (k : ℕ) :
    boundaryDiagonalScalar b c k ≠ 0 := by
  unfold boundaryDiagonalScalar
  apply mul_ne_zero
  · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  · exact_mod_cast (coeff_pos hc k).ne'

/-- The positive-t FDSP2 Jet theorem does not itself contain this
boundary label. This proposition records the separate extension
needed to apply the existing prime-row/germ-independence machinery
at t=0. -/
def BoundaryJetPrimeIndependence
    (b : ℕ) (c : ℕ → ℕ) : Prop :=
  LinearIndependent ℂ
    (fun i : ℕ × ℕ => fun p : Nat.Primes =>
      boundaryOddJetCoefficient b c ⟨i.2,i.1⟩ p.val)

/-- The remaining point-specialization obstruction is independent
of the coefficient-level boundary identity. -/
def BoundaryPointRelationReflection
    (f : ℕ × ℕ → RightGerm) (x : ℕ × ℕ → ℂ) : Prop :=
  ∀ P : MvPolynomial (ℕ × ℕ) ℚ,
    MvPolynomial.aeval x P = 0 →
      MvPolynomial.aeval f P = 0

end FDSNOZDIFaithfulSpecialization
