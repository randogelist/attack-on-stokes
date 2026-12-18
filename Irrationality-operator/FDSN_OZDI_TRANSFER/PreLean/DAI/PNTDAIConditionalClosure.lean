import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.NumberTheory.LSeries.Injectivity
import FDSN_OZDI_TRANSFER.PreLean.Framework.AHVRMomentAdapter
import FDSN_OZDI_TRANSFER.PreLean.Spine.StructuralEquivalence
import FDSN_OZDI_PRIME_LIFT.PrimeLiftCanonical

/-!
# PNT-DAI => OZDI: minimal conditional receiver

This module deliberately avoids importing AHVRMomentInterchange and
MomentPrimeRecovery. Those experimental files currently contain
unresolved elaboration failures and a transitive sorryAx warning.

The PNT-DAI hypothesis is relation-sensitive annihilation of the
finite P-gradient moment combination. The exact moment reconstruction,
Dirichlet-series summability, and prime-row independence remain
separate explicit hypotheses. This is the intended conditional
closure contract; it does not prove the analytical PNT-DAI input.
-/

noncomputable section

namespace FDSNOZDITransfer.PreLean.DAI

open FDSNOZDITransfer.PreLean
open FDSNOZDITransfer.PreLean.AnalyticalArithmeticClosure.AHVRMoment
open FDSNOZDIPrimeLift
open CX01OZDI
open Filter

/-- Relation-sensitive output required from PNT-DAI. -/
abbrev PNT_DAI_RELATION_MOMENT_ADMISSION
    (D : PrincipalAHVRMomentData) : Prop :=
  RelationImpliesMomentAnnihilation D

/-- PNT-DAI's conditional analytical output, kept distinct from
ordinary prime equidistribution. -/
def PNT_DAI (D : PrincipalAHVRMomentData) : Prop :=
  PNT_DAI_RELATION_MOMENT_ADMISSION D

/-- A relation-annihilated P-gradient transform has zero Dirichlet
coefficients, provided its exact reconstruction and summability are
supplied. -/
theorem dirichletCoeff_zero_of_PNT_DAI
    (D : PrincipalAHVRMomentData)
    (hReconstruction : PGradientMomentReconstruction D)
    (hSummable : ∀ P : CX01OZDI.Poly,
      LSeriesSummable (pGradientDirichletCoeff P) (2 : ℂ))
    (hPNT_DAI : PNT_DAI D)
    (P : CX01OZDI.Poly) (hP : Relation P)
    {n : ℕ} (hn : n ≠ 0) :
    pGradientDirichletCoeff P n = 0 := by
  have hAbscissa :
      LSeries.abscissaOfAbsConv (pGradientDirichletCoeff P) < ⊤ := by
    have hs := hSummable P
    exact hs.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top 2)
  have hZeroAbscissa :
      LSeries.abscissaOfAbsConv (fun _ : ℕ => (0 : ℂ)) < ⊤ := by
    have hle :
        LSeries.abscissaOfAbsConv (fun _ : ℕ => (0 : ℂ)) ≤ 1 :=
      LSeries.abscissaOfAbsConv_le_of_le_const
        ⟨0, by intro j hj; simp⟩
    exact hle.trans_lt (EReal.coe_lt_top 1)
  have hEvent :
      (fun x : ℝ => LSeries (pGradientDirichletCoeff P) (x : ℂ)) =ᶠ[atTop]
      (fun x : ℝ => LSeries (fun _ : ℕ => (0 : ℂ)) (x : ℂ)) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hx' : 1 < (x : ℂ).re := by
      exact_mod_cast (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) hx)
    have hzero : pGradientVonMangoldtTransform P (x : ℂ) = 0 := by
      rw [← hReconstruction P (x : ℂ) hx']
      exact hPNT_DAI P hP (x : ℂ) hx'
    change LSeries (pGradientDirichletCoeff P) (x : ℂ) =
      LSeries (0 : ℕ → ℂ) (x : ℂ)
    rw [LSeries_zero]
    exact hzero
  exact LSeries.eq_of_LSeries_eventually_eq
    hAbscissa hZeroAbscissa hEvent hn

/-- Von-Mangoldt is nonzero at every prime, so Dirichlet coefficient
vanishing gives vanishing of the P-functional predecessor coefficient. -/
theorem coefficient_zero_at_prime_of_PNT_DAI
    (D : PrincipalAHVRMomentData)
    (hReconstruction : PGradientMomentReconstruction D)
    (hSummable : ∀ P : CX01OZDI.Poly,
      LSeriesSummable (pGradientDirichletCoeff P) (2 : ℂ))
    (hPNT_DAI : PNT_DAI D)
    (P : CX01OZDI.Poly) (hP : Relation P) (p : Nat.Primes) :
    coefficient P (p.val - 1) = 0 := by
  have hDirichlet :=
    dirichletCoeff_zero_of_PNT_DAI
      D hReconstruction hSummable hPNT_DAI P hP p.property.ne_zero
  have hLambda :
      (ArithmeticFunction.vonMangoldt p.val : ℂ) ≠ 0 := by
    rw [ArithmeticFunction.vonMangoldt_apply_prime p.property]
    exact_mod_cast
      (ne_of_gt (Real.log_pos (by exact_mod_cast p.property.one_lt)))
  have hmul :
      (ArithmeticFunction.vonMangoldt p.val : ℂ) *
        coefficient P (p.val - 1) = 0 := by
    simpa [pGradientDirichletCoeff] using hDirichlet
  exact (mul_eq_zero.mp hmul).resolve_left hLambda

/-- Conditional PNT-DAI closure. The minimal-relation bridge supplies
a relation with a nonzero evaluated gradient; prime-row independence
then finds a prime contradicting the coefficient vanishing. -/
theorem ozdi_of_PNT_DAI
    (D : PrincipalAHVRMomentData)
    (hReconstruction : PGradientMomentReconstruction D)
    (hSummable : ∀ P : CX01OZDI.Poly,
      LSeriesSummable (pGradientDirichletCoeff P) (2 : ℂ))
    (hRows : PrimeRowsIndependent)
    (hPNT_DAI : PNT_DAI D) :
    _root_.OZDI.Statement := by
  by_contra hOZDI
  obtain ⟨P, hminimal, hRelation, hGradient⟩ :=
    minimalRelationBridge_derived hOZDI
  obtain ⟨i, hi⟩ := hGradient
  obtain ⟨p, hrow⟩ :=
    exists_prime_nonzero_gradient_row hRows P ⟨i, hi⟩
  have hcoeff :=
    coefficient_zero_at_prime_of_PNT_DAI
      D hReconstruction hSummable hPNT_DAI P hRelation p
  have hrowCoeff := coefficient_at_prime_predecessor P p
  exact hrow (hrowCoeff.symm.trans hcoeff)

/-- Public conditional endpoint: PNT-DAI plus exact arithmetic
reconstruction, coefficient summability and prime-row independence
imply numerical odd-zeta algebraic independence. -/
def PNT_DAI_OZDI_CONDITIONAL_CLOSURE : Prop :=
  ∀ (D : PrincipalAHVRMomentData),
    PGradientMomentReconstruction D →
    (∀ P : CX01OZDI.Poly, LSeriesSummable (pGradientDirichletCoeff P) (2 : ℂ)) →
    PrimeRowsIndependent →
    PNT_DAI D →
    _root_.OZDI.Statement

theorem pnt_dai_ozdi_conditional_closure :
    PNT_DAI_OZDI_CONDITIONAL_CLOSURE := by
  intro D hReconstruction hSummable hRows hPNT_DAI
  exact ozdi_of_PNT_DAI
    D hReconstruction hSummable hRows hPNT_DAI

#check PNT_DAI
#check PNT_DAI_RELATION_MOMENT_ADMISSION
#check dirichletCoeff_zero_of_PNT_DAI
#check coefficient_zero_at_prime_of_PNT_DAI
#check ozdi_of_PNT_DAI
#check PNT_DAI_OZDI_CONDITIONAL_CLOSURE
#check pnt_dai_ozdi_conditional_closure

#print axioms dirichletCoeff_zero_of_PNT_DAI
#print axioms coefficient_zero_at_prime_of_PNT_DAI
#print axioms ozdi_of_PNT_DAI
#print axioms pnt_dai_ozdi_conditional_closure

end FDSNOZDITransfer.PreLean.DAI
