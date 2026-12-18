import Mathlib.NumberTheory.LSeries.Injectivity
import FDSN_OZDI_TRANSFER.PreLean.Framework.AHVRMomentInterchange
import FDSN_OZDI_PRIME_LIFT.PrimeLift

/-!
# P-admission: moment annihilation -> prime coefficients -> OZDI

This is the downstream coefficient-recovery leg of the P checkpoint.
It uses uniqueness of a convergent Dirichlet series, then the
nonvanishing of the von-Mangoldt weight at primes, and finally the
FDSN/FDSP2 prime-row receiver.

The local theorem below accepts annihilation for one fixed relation,
which is the exact interface needed by the minimal-relation contradiction.
-/ 

noncomputable section

namespace FDSNOZDITransfer.PreLean.AnalyticalArithmeticClosure.AHVRMoment

open CX01OZDI
open FDSNOZDIPrimeLift
open FDSNOZDITransfer.PreLean
open FDSNOZDITransfer.PreLean.SelectedAX

/-- A fixed relation's P-gradient moment transform vanishes on the
right half-plane, so every positive Dirichlet coefficient vanishes. -/
theorem dirichletCoeff_zero_of_single_relation_moment_admission
    (D : PrincipalAHVRMomentData)
    (hReconstruction : PGradientMomentReconstruction D)
    (P : Poly) (hP : Relation P)
    (hAdmission : ∀ s : ℂ, 1 < s.re →
      pGradientMomentCombination D P s = 0)
    {n : ℕ} (hn : n ≠ 0) :
    pGradientDirichletCoeff P n = 0 := by
  have hAbscissa :
      LSeries.abscissaOfAbsConv (pGradientDirichletCoeff P) < ⊤ := by
    have hs : LSeriesSummable (pGradientDirichletCoeff P) (2 : ℂ) :=
      pGradientDirichletCoeff_summable P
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
      exact hAdmission (x : ℂ) hx'
    simpa [pGradientVonMangoldtTransform] using hzero
  exact LSeries.eq_of_LSeries_eventually_eq
    hAbscissa hZeroAbscissa hEvent hn

/-- Uniform relation-sensitive moment annihilation gives the fixed
relation hypothesis required by Dirichlet coefficient recovery. -/
theorem dirichletCoeff_zero_of_relation_moment_admission
    (D : PrincipalAHVRMomentData)
    (hReconstruction : PGradientMomentReconstruction D)
    (hAdmission : RelationImpliesMomentAnnihilation D)
    (P : Poly) (hP : Relation P)
    {n : ℕ} (hn : n ≠ 0) :
    pGradientDirichletCoeff P n = 0 :=
  dirichletCoeff_zero_of_single_relation_moment_admission
    D hReconstruction P hP
    (fun s hs => hAdmission P hP s hs) hn

/-- At a prime, the von-Mangoldt factor is nonzero, so Dirichlet
coefficient recovery gives the corresponding P-functional coefficient. -/
theorem coefficient_zero_at_prime_of_relation_moment_admission
    (D : PrincipalAHVRMomentData)
    (hReconstruction : PGradientMomentReconstruction D)
    (hAdmission : RelationImpliesMomentAnnihilation D)
    (P : Poly) (hP : Relation P) (p : Nat.Primes) :
    coefficient P (p.val - 1) = 0 := by
  have hDirichlet :=
    dirichletCoeff_zero_of_relation_moment_admission
      D hReconstruction hAdmission P hP p.property.ne_zero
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

/-- Prime-row independence converts vanishing of every prime P-row
into vanishing of the complete evaluated polynomial gradient. -/
theorem gradient_zero_of_relation_moment_admission
    (hRows : PrimeRowsIndependent)
    (D : PrincipalAHVRMomentData)
    (hReconstruction : PGradientMomentReconstruction D)
    (hAdmission : RelationImpliesMomentAnnihilation D)
    (P : Poly) (hP : Relation P) :
    ∀ i : Index, gradient P i = 0 := by
  intro i
  by_contra hi
  obtain ⟨p, hrow⟩ :=
    exists_prime_nonzero_gradient_row hRows P ⟨i, hi⟩
  have hcoeff :=
    coefficient_zero_at_prime_of_relation_moment_admission
      D hReconstruction hAdmission P hP p
  have hrowCoeff := coefficient_at_prime_predecessor P p
  exact hrow (hrowCoeff.symm.trans hcoeff)

/-- The actual two-input analytical condition: RH and cofinal QQRH
must force relation-sensitive annihilation of the canonical principal
moment combination throughout Re(s)>1. -/
def RHQQRHImpliesMomentAnnihilation
    (D : PrincipalAHVRMomentData) : Prop :=
  ∀ (hRH : ClassicalRH), CofinalQQRH →
    ∀ P : Poly, Relation P →
      ∀ s : ℂ, 1 < s.re →
        pGradientMomentCombination D P s = 0

/-- Downstream P-admission theorem: relation-sensitive moment
annihilation plus the FDSP2/FDSN prime-row receiver excludes every
nonzero minimal polynomial relation and yields OZDI. -/
theorem ozdi_of_relation_moment_admission
    (hRows : PrimeRowsIndependent)
    (D : PrincipalAHVRMomentData)
    (hReconstruction : PGradientMomentReconstruction D)
    (hAdmission : RelationImpliesMomentAnnihilation D) :
    _root_.OZDI.Statement := by
  by_contra hOZDI
  obtain ⟨P, hminimal, hRelation, hGradient⟩ :=
    minimalRelationBridge_derived hOZDI
  have hzero :=
    gradient_zero_of_relation_moment_admission
      hRows D hReconstruction hAdmission P hRelation
  obtain ⟨i, hi⟩ := hGradient
  exact hi (hzero i)

/-- Conditional OZDI receiver with the requested RH and cofinal-QQRH
inputs made explicit. -/
theorem ozdi_of_RH_cofinal_moment_admission
    (hRows : PrimeRowsIndependent)
    (D : PrincipalAHVRMomentData)
    (hReconstruction : PGradientMomentReconstruction D)
    (hRH : ClassicalRH)
    (hCofinal : CofinalQQRH)
    (hAdmission : RHQQRHImpliesMomentAnnihilation D) :
    _root_.OZDI.Statement :=
  ozdi_of_relation_moment_admission hRows D hReconstruction
    (fun P hP s hs => hAdmission hRH hCofinal P hP s hs)

#check dirichletCoeff_zero_of_single_relation_moment_admission
#check dirichletCoeff_zero_of_relation_moment_admission
#check coefficient_zero_at_prime_of_relation_moment_admission
#check gradient_zero_of_relation_moment_admission
#check RHQQRHImpliesMomentAnnihilation
#check ozdi_of_RH_cofinal_moment_admission
#check ozdi_of_relation_moment_admission

#print axioms dirichletCoeff_zero_of_single_relation_moment_admission
#print axioms dirichletCoeff_zero_of_relation_moment_admission
#print axioms coefficient_zero_at_prime_of_relation_moment_admission
#print axioms gradient_zero_of_relation_moment_admission
#print axioms ozdi_of_RH_cofinal_moment_admission
#print axioms ozdi_of_relation_moment_admission

end FDSNOZDITransfer.PreLean.AnalyticalArithmeticClosure.AHVRMoment
