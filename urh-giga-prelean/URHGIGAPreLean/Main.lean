import RHRed.GIGAGP_E01.CX_GIGA_GP
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.M_URH_EQUIVALENCE.main
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.M_URH_EQUIVALENCE.FiniteExistence
import TheEndOfRH.UniversalRH.AxiomaticContext

/-!
# GIGA admission to selected Universal RH: PreLean interface

This module composes the fixed-scalar GIGA admission interface with the
existing M_URH finite-certificate receiver.

It does NOT assert that the bridge data below exist. The open obligations
are fields of GIGAURHBridge, so the final conditional theorem is valid
only after those fields have been constructed from GIGA admission and the
frozen selected-family data.

No RH, GRH, Universal RH, or additional conjectural axiom is introduced.
-/

set_option autoImplicit false

noncomputable section

namespace URHGIGAPreLean

open TheEndOfRH TheEndOfRH.RHAxioms
open GPArithmetic Module

/-- The only intended conjectural input: fixed-scalar GIGA admission. -/
abbrev GIGAAdmission
    (Wstar : (Q : Parameters) → Data Q → ℂ) : Prop :=
  GPArithmetic.CX_GIGA_GP Wstar

/-- Bridge obligations from GIGA certificates to the exact finite receiver.

QAt and dataAt choose the actual GIGA Data instance attached to a finite
witness. nativeSound must derive every M_URH pass inequality from the native
certificate for that same witness. finiteWitness_of_admission is the
central arithmetic extraction: it must construct an admissible witness
with negative score from CX_GIGA_GP, not assume its existence.

The row calibration and coverage are the exact M_URH receiver interfaces.
They must be proved for the frozen selectedUniversal family.
-/
structure GIGAURHBridge
    (Wstar : (Q : Parameters) → Data Q → ℂ) where
  provider : MURHEquivalence.Provider
  level : ℕ
  line : ℕ → Prop
  rowCalibration :
    MURHEquivalence.RowCalibration provider level line
  selectedCoverage :
    MURHEquivalence.Coverage line
      (UNIVERSAL_RH selectedUniversal)
  admissible : ℕ → Bool
  score : ℕ → ℤ
  QAt : ℕ → Parameters
  dataAt : (w : ℕ) → Data (QAt w)
  nativeSound :
    ∀ w : ℕ, admissible w = true → score w < 0 →
      GPArithmetic.NativeGIGACertificate (dataAt w)
        (Wstar (QAt w) (dataAt w)) →
      MURHEquivalence.AllPass provider level
  finiteWitness_of_admission :
    GIGAAdmission Wstar →
      ∃ w : ℕ, admissible w = true ∧ score w < 0

/-- Turn bridge certificate soundness into the existing finite witness
backend. The proof uses the native certificate extracted from CX_GIGA_GP
for the exact Data instance attached to the witness. -/
def witnessBackend
    {Wstar : (Q : Parameters) → Data Q → ℂ}
    (B : GIGAURHBridge Wstar)
    (hCX : GIGAAdmission Wstar) :
    MURHEquivalence.WitnessBackend B.provider B.level where
  admissible := B.admissible
  F := B.score
  sound := by
    intro hw
    obtain ⟨w, hadm, hscore⟩ := hw
    have hcert :
        GPArithmetic.NativeGIGACertificate (B.dataAt w)
          (Wstar (B.QAt w) (B.dataAt w)) :=
      GPArithmetic.cx_giga_gp_nativeCertificate hCX (B.QAt w) (B.dataAt w)
    exact B.nativeSound w hadm hscore hcert

/-- Conditional composition theorem. Once the substantive bridge
constructions in GIGAURHBridge are proved, CX_GIGA_GP alone supplies the
finite witness; the established M_URH receiver yields selectedUniversal.
-/
theorem selected_URH_of_CX_GIGA_GP
    {Wstar : (Q : Parameters) → Data Q → ℂ}
    (hCX : GIGAAdmission Wstar)
    (B : GIGAURHBridge Wstar) :
    UNIVERSAL_RH selectedUniversal := by
  let backend := witnessBackend B hCX
  have hw := B.finiteWitness_of_admission hCX
  exact MURHEquivalence.URH_OF_FINITE_EXISTENCE
    B.rowCalibration B.selectedCoverage backend hw

/-- The remaining bridge is intentionally exposed as construction
obligations rather than hidden in one opaque assumption:
finiteWitness_of_admission, nativeSound, rowCalibration, selectedCoverage.
-/
theorem target_shape
    {Wstar : (Q : Parameters) → Data Q → ℂ}
    (hCX : GIGAAdmission Wstar)
    (B : GIGAURHBridge Wstar) :
    UNIVERSAL_RH selectedUniversal :=
  selected_URH_of_CX_GIGA_GP hCX B

end URHGIGAPreLean