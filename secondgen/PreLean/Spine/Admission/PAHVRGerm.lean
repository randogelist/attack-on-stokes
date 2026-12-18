import PreLean.Spine.Admission.PAtoms
import AHVRPrimeMoments
import Mathlib.Tactic.Linarith

/-!
The conductor-one AHVR Euler germ evaluated on finite P-gradient coordinates.
The moment convention in AHVR uses positive powers of log, so each signed
tangent coordinate carries exactly one factor (-1)^m.
-/

noncomputable section

namespace Secondgen.Admission
open AHVR.PrimeReconstruction

/-- Atom n corresponds to the positive integer n+1. -/
def mangoldtBeta (I : Finset Index) (p : Poly) (n : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt (n + 1) : ℂ) * beta I p n

def ahvrTangent (s : ℂ) (i : Index) : ℂ :=
  (-1 : ℂ) ^ i.2 * primePowerMoment (1 : DirichletCharacter ℂ 1) i.2
    (s + ((2 * i.1 + 3 : ℕ) : ℂ))

def ahvrGermJet (s : ℂ) (i : Index) : ℂ :=
  iteratedDeriv i.2 (eulerGermValue (1 : DirichletCharacter ℂ 1))
    (s + ((2 * i.1 + 3 : ℕ) : ℂ))

/-- The provider's correction includes the principal pole as well as the completion. -/
def ahvrCorrectionJet (s : ℂ) (i : Index) : ℂ :=
  iteratedDeriv i.2 (eulerCorrection (1 : DirichletCharacter ℂ 1))
    (s + ((2 * i.1 + 3 : ℕ) : ℂ))

theorem ahvr_shift_re (s : ℂ) (hs : -2 < s.re) (i : Index) :
    1 < (s + ((2 * i.1 + 3 : ℕ) : ℂ)).re := by
  rw [Complex.add_re, Complex.natCast_re, Nat.cast_add, Nat.cast_mul]
  norm_num
  linarith [Nat.cast_nonneg (α := ℝ) i.1]

theorem ahvr_germ_jet_eq (s : ℂ) (hs : -2 < s.re) (i : Index) :
    ahvrGermJet s i = ahvrCorrectionJet s i - ahvrTangent s i :=
  eulerGerm_iteratedDeriv_eq_primePowerMoment (1 : DirichletCharacter ℂ 1)
    DirichletCharacter.isPrimitive_one_level_one i.2 (ahvr_shift_re s hs i)

/-- The AHVR moment response is the exact difference of the correction and germ jets. -/
theorem ahvr_euler_pairing (I : Finset Index) (p : Poly) (s : ℂ) (hs : -2 < s.re) :
    PFunctional I p (ahvrTangent s) =
      PFunctional I p (ahvrCorrectionJet s) - PFunctional I p (ahvrGermJet s) := by
  unfold PFunctional
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [ahvr_germ_jet_eq s hs, ← mul_sub, sub_sub_cancel]

end Secondgen.Admission
