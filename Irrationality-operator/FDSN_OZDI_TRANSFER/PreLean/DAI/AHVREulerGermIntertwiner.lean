import AHVRPrimeMoments
import FDSN_OZDI_TRANSFER.PreLean.DAI.AHVRPrincipalMomentAdapter
import FDSN_OZDI_TRANSFER.PreLean.DAI.PNTDAIConditionalClosure

/-!
# AHVR Euler-germ / P-gradient intertwiner

This module packages the existing AHVR derivative identity into the
finite P-gradient combination used by PNT-DAI. It derives the exact
correction-minus-Mangoldt-moment decomposition. It does not derive
relation-sensitive annihilation.
-/

noncomputable section

namespace FDSNOZDITransfer.PreLean.DAI

open FDSNOZDITransfer.PreLean.AnalyticalArithmeticClosure.AHVRMoment
open CX01OZDI
open AHVR.PrimeReconstruction
open scoped BigOperators

private abbrev principalCharacter : DirichletCharacter ℂ 1 :=
  (1 : DirichletCharacter ℂ 1)


/-- The distinguished AHVR moment-test direction at parameter s.
It is a vector in the same coordinate space as the P-admission tangent;
admissibility as an actual deformation tangent is a separate obligation. -/
def ahvrMomentTangent
    (D : PrincipalAHVRMomentData) (s : ℂ) (i : Index) : ℂ :=
  ((-1 : ℂ) ^ i.2) *
    D.moment i.2 (s + (2 * i.1 + 3 : ℕ))

/-- The finite P-functional pairing with the AHVR moment-test direction.
Its definition matches the finite sum defining Secondgen.Admission.PFunctional
once the two packages' identical Index, Poly and evaluated-gradient
definitions are unfolded. -/
def ahvrMomentTangentPairing
    (D : PrincipalAHVRMomentData) (P : Poly) (s : ℂ) : ℂ :=
  ∑ i ∈ P.vars, gradient P i * ahvrMomentTangent D s i

/-- Exact finite-coordinate identification of the AHVR moment transform
with the P-functional evaluated on its distinguished moment-test vector. -/
theorem ahvrMomentTangentPairing_eq_momentCombination
    (D : PrincipalAHVRMomentData) (P : Poly) (s : ℂ) :
    ahvrMomentTangentPairing D P s =
      pGradientMomentCombination D P s := by
  unfold ahvrMomentTangentPairing ahvrMomentTangent
    pGradientMomentCombination
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Relation-sensitive annihilation expressed directly as P-functional
annihilation on the distinguished AHVR moment-test directions. -/
def RelationImpliesAHVRMomentTangentAnnihilation
    (D : PrincipalAHVRMomentData) : Prop :=
  ∀ P : Poly, Relation P →
    ∀ s : ℂ, 1 < s.re →
      ahvrMomentTangentPairing D P s = 0

/-- PNT-DAI is exactly P-functional annihilation on the AHVR
moment-test family. This does not say the test directions are
admissible FDSP tangents. -/
theorem PNT_DAI_iff_AHVRMomentTangentAnnihilation
    (D : PrincipalAHVRMomentData) :
    PNT_DAI D ↔ RelationImpliesAHVRMomentTangentAnnihilation D := by
  constructor
  · intro h P hP s hs
    rw [ahvrMomentTangentPairing_eq_momentCombination]
    exact h P hP s hs
  · intro h P hP s hs
    rw [← ahvrMomentTangentPairing_eq_momentCombination]
    exact h P hP s hs

/-- The finite P-gradient combination of principal Euler-germ derivatives. -/
def ahvrEulerGermCombination (P : Poly) (s : ℂ) : ℂ :=
  ∑ i ∈ P.vars,
    gradient P i *
      iteratedDeriv i.2 (eulerGermValue principalCharacter)
        (s + (2 * i.1 + 3 : ℕ))

/-- The matching explicit Euler, Gamma and pole-correction combination. -/
def ahvrEulerCorrectionCombination (P : Poly) (s : ℂ) : ℂ :=
  ∑ i ∈ P.vars,
    gradient P i *
      iteratedDeriv i.2 (eulerCorrection principalCharacter)
        (s + (2 * i.1 + 3 : ℕ))


/-- The explicit conductor-one correction: completion/Gamma contribution
plus the principal pole compensator. -/
def ahvrPrincipalExplicitCorrection (s : ℂ) : ℂ :=
  completionCorrection principalCharacter s + (s - 1)⁻¹

/-- Finite P-gradient combination of the explicit conductor-one
completion and principal-pole correction. -/
def ahvrPrincipalExplicitCorrectionCombination (P : Poly) (s : ℂ) : ℂ :=
  ∑ i ∈ P.vars,
    gradient P i *
      iteratedDeriv i.2 ahvrPrincipalExplicitCorrection
        (s + (2 * i.1 + 3 : ℕ))

/-- At conductor one the correction is exactly the completion correction
plus the principal pole term. This is a definitional source identity,
not an asymptotic approximation. -/
theorem principalEulerCorrection_eq_explicit (s : ℂ) :
    eulerCorrection principalCharacter s =
      ahvrPrincipalExplicitCorrection s := by
  simp [eulerCorrection, ahvrPrincipalExplicitCorrection,
    principalCharacter]

/-- The finite correction combination can be read directly as the
completion/Gamma contribution together with the principal pole
compensator, before any differentiation or cancellation is attempted. -/
theorem ahvrEulerCorrectionCombination_eq_explicit
    (P : Poly) (s : ℂ) :
    ahvrEulerCorrectionCombination P s =
      ahvrPrincipalExplicitCorrectionCombination P s := by
  unfold ahvrEulerCorrectionCombination
    ahvrPrincipalExplicitCorrectionCombination
  have hfun :
      eulerCorrection principalCharacter =
        ahvrPrincipalExplicitCorrection := by
    funext z
    exact principalEulerCorrection_eq_explicit z
  rw [hfun]

/-- The Mangoldt moment combination in the exact sign convention of PNT-DAI. -/
def ahvrPrimePowerMomentCombination (P : Poly) (s : ℂ) : ℂ :=
  ∑ i ∈ P.vars,
    gradient P i * ((-1 : ℂ) ^ i.2) *
      primePowerMoment principalCharacter i.2
        (s + (2 * i.1 + 3 : ℕ))

/-- The actual AHVR moment instance is definitionally the same finite
prime-power moment combination. -/
theorem ahvrPrimePowerMomentCombination_eq_adapter
    (P : Poly) (s : ℂ) :
    ahvrPrimePowerMomentCombination P s =
      pGradientMomentCombination ahvrPrincipalMomentData P s := by
  unfold ahvrPrimePowerMomentCombination pGradientMomentCombination
    ahvrPrincipalMomentData
  rfl

/-- Each shifted Euler-germ derivative is its explicit correction minus
the signed prime-power moment, on the absolute-convergence half-plane. -/
theorem ahvrEulerGermCombination_eq_correction_sub_moments
    (P : Poly) (s : ℂ) (hs : 1 < s.re) :
    ahvrEulerGermCombination P s =
      ahvrEulerCorrectionCombination P s -
        ahvrPrimePowerMomentCombination P s := by
  classical
  unfold ahvrEulerGermCombination ahvrEulerCorrectionCombination
    ahvrPrimePowerMomentCombination
  have hshift (i : Index) :
      1 < (s + (2 * i.1 + 3 : ℕ)).re := by
    rw [Complex.add_re]
    have hn : 0 ≤ ((2 * i.1 + 3 : ℕ) : ℂ).re := by
      exact_mod_cast (Nat.zero_le (2 * i.1 + 3))
    linarith
  calc
    (∑ i ∈ P.vars,
      gradient P i *
        iteratedDeriv i.2 (eulerGermValue principalCharacter)
          (s + (2 * i.1 + 3 : ℕ)))
      =
    ∑ i ∈ P.vars,
      gradient P i *
        (iteratedDeriv i.2 (eulerCorrection principalCharacter)
          (s + (2 * i.1 + 3 : ℕ)) -
         (-1 : ℂ) ^ i.2 *
          primePowerMoment principalCharacter i.2
            (s + (2 * i.1 + 3 : ℕ))) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact congrArg (fun z : ℂ => gradient P i * z)
          (eulerGerm_iteratedDeriv_eq_primePowerMoment
            principalCharacter DirichletCharacter.isPrimitive_one_level_one
            i.2 (hshift i))
    _ =
    ∑ i ∈ P.vars,
      (gradient P i *
        iteratedDeriv i.2 (eulerCorrection principalCharacter)
          (s + (2 * i.1 + 3 : ℕ)) -
       gradient P i * ((-1 : ℂ) ^ i.2) *
        primePowerMoment principalCharacter i.2
          (s + (2 * i.1 + 3 : ℕ))) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
    _ =
    (∑ i ∈ P.vars,
      gradient P i *
        iteratedDeriv i.2 (eulerCorrection principalCharacter)
          (s + (2 * i.1 + 3 : ℕ))) -
    (∑ i ∈ P.vars,
      gradient P i * ((-1 : ℂ) ^ i.2) *
        primePowerMoment principalCharacter i.2
          (s + (2 * i.1 + 3 : ℕ))) := by
        rw [Finset.sum_sub_distrib]

/-- Main attachment: the finite AHVR Euler-germ combination is exactly
its explicit correction minus the existing PNT-DAI P-gradient moment. -/
theorem ahvrEulerGermCombination_eq_correction_sub_PGradientMoment
    (P : Poly) (s : ℂ) (hs : 1 < s.re) :
    ahvrEulerGermCombination P s =
      ahvrEulerCorrectionCombination P s -
        pGradientMomentCombination ahvrPrincipalMomentData P s := by
  rw [ahvrEulerGermCombination_eq_correction_sub_moments P s hs,
    ahvrPrimePowerMomentCombination_eq_adapter]


/-- Relation-sensitive Euler/correction balance. This is the exact
AHVR-side form of PNT-DAI admission after the prime-power moments have
been eliminated using the derivative identity. -/
def RelationImpliesAHVREulerCorrectionBalance : Prop :=
  ∀ P : Poly, Relation P →
    ∀ s : ℂ, 1 < s.re →
      ahvrEulerGermCombination P s =
        ahvrEulerCorrectionCombination P s

/-- PNT-DAI admission is equivalent to the corresponding relation-
sensitive Euler-germ/correction balance for the actual AHVR principal
moment provider. This is a change of analytical interface, not a proof
of either universal admission statement. -/
theorem PNT_DAI_iff_AHVREulerCorrectionBalance :
    PNT_DAI ahvrPrincipalMomentData ↔
      RelationImpliesAHVREulerCorrectionBalance := by
  constructor
  · intro hPNT P hP s hs
    have hMoment :
        pGradientMomentCombination ahvrPrincipalMomentData P s = 0 :=
      hPNT P hP s hs
    rw [ahvrEulerGermCombination_eq_correction_sub_PGradientMoment P s hs,
      hMoment]
    simp
  · intro hBalance P hP s hs
    have hId :=
      ahvrEulerGermCombination_eq_correction_sub_PGradientMoment P s hs
    have hBal := hBalance P hP s hs
    have hEq :
        ahvrEulerCorrectionCombination P s -
          pGradientMomentCombination ahvrPrincipalMomentData P s =
        ahvrEulerCorrectionCombination P s := by
      calc
        _ = ahvrEulerGermCombination P s := hId.symm
        _ = ahvrEulerCorrectionCombination P s := hBal
    calc
      pGradientMomentCombination ahvrPrincipalMomentData P s =
          ahvrEulerCorrectionCombination P s -
            (ahvrEulerCorrectionCombination P s -
              pGradientMomentCombination ahvrPrincipalMomentData P s) := by ring
      _ = ahvrEulerCorrectionCombination P s -
            ahvrEulerCorrectionCombination P s := by rw [hEq]
      _ = 0 := sub_self _


/-- Relation-sensitive balance stated using the explicit conductor-one
completion/Gamma and principal-pole correction, with no hidden correction
abbreviation. -/
def RelationImpliesAHVRExplicitCorrectionBalance : Prop :=
  ∀ P : Poly, Relation P →
    ∀ s : ℂ, 1 < s.re →
      ahvrEulerGermCombination P s =
        ahvrPrincipalExplicitCorrectionCombination P s

/-- The explicit-correction formulation is equivalent to PNT-DAI.
It is still the full relation-sensitive admission obligation. -/
theorem PNT_DAI_iff_AHVRExplicitCorrectionBalance :
    PNT_DAI ahvrPrincipalMomentData ↔
      RelationImpliesAHVRExplicitCorrectionBalance := by
  have hiff :
      RelationImpliesAHVREulerCorrectionBalance ↔
        RelationImpliesAHVRExplicitCorrectionBalance := by
    constructor
    · intro h P hP s hs
      rw [← ahvrEulerCorrectionCombination_eq_explicit P s]
      exact h P hP s hs
    · intro h P hP s hs
      rw [ahvrEulerCorrectionCombination_eq_explicit P s]
      exact h P hP s hs
  exact PNT_DAI_iff_AHVREulerCorrectionBalance.trans hiff

#check ahvrMomentTangent
#check ahvrMomentTangentPairing
#check ahvrMomentTangentPairing_eq_momentCombination
#check RelationImpliesAHVRMomentTangentAnnihilation
#check PNT_DAI_iff_AHVRMomentTangentAnnihilation
#check ahvrEulerGermCombination
#check ahvrEulerCorrectionCombination
#check ahvrPrincipalExplicitCorrection
#check ahvrPrincipalExplicitCorrectionCombination
#check principalEulerCorrection_eq_explicit
#check ahvrEulerCorrectionCombination_eq_explicit
#check ahvrPrimePowerMomentCombination
#check ahvrPrimePowerMomentCombination_eq_adapter
#check ahvrEulerGermCombination_eq_correction_sub_moments
#check ahvrEulerGermCombination_eq_correction_sub_PGradientMoment
#check RelationImpliesAHVREulerCorrectionBalance
#check PNT_DAI_iff_AHVREulerCorrectionBalance
#check RelationImpliesAHVRExplicitCorrectionBalance
#check PNT_DAI_iff_AHVRExplicitCorrectionBalance

#print axioms ahvrMomentTangentPairing_eq_momentCombination
#print axioms PNT_DAI_iff_AHVRMomentTangentAnnihilation
#print axioms ahvrEulerCorrectionCombination_eq_explicit
#print axioms ahvrEulerGermCombination_eq_correction_sub_PGradientMoment
#print axioms PNT_DAI_iff_AHVREulerCorrectionBalance
#print axioms PNT_DAI_iff_AHVRExplicitCorrectionBalance

end FDSNOZDITransfer.PreLean.DAI
