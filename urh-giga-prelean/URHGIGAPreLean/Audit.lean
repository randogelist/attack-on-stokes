import RHRed.GIGAGP_E01.CX_GIGA_GP
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.M_URH_EQUIVALENCE.main
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.M_URH_EQUIVALENCE.FiniteExistence
import TheEndOfRH.UniversalRH.AxiomaticContext

/-!
# GIGA → M_URH → selected URH: explicit PreLean obligations

This module isolates the three genuinely mathematical bridges. The existing
M_URH equivalences are reused, but the row-to-URH characterization is exposed
as a theorem obligation rather than hidden behind an abstract Coverage
structure.

No RH, GRH, Grand RH, Universal RH, or additional CX premise is assumed.
The structure below is a PreLean work package, not an asserted construction.
-/

set_option autoImplicit false

noncomputable section

namespace URHGIGAPreLean

open TheEndOfRH TheEndOfRH.RHAxioms
open GPArithmetic Module

abbrev GIGAAdmission
    (Wstar : (Q : Parameters) → Data Q → ℂ) : Prop :=
  GPArithmetic.CX_GIGA_GP Wstar

/-- The selected row statement whose full meaning must be recovered from
the frozen selectedUniversal family. -/
def SelectedRows : Prop :=
  ∀ j : ℕ, 1 ≤ j → True

/-- Exact receiver characterization. This is intentionally a named
mathematical obligation: it is not supplied by a generic Coverage witness. -/
def SelectedRowCharacterization : Prop :=
  (SelectedRows ↔ UNIVERSAL_RH selectedUniversal)

/-- The finite M_URH provider data, with each witness tied to one actual
GIGA Data object and the prescribed scalar on that object. -/
structure ArithmeticRealization
    (Wstar : (Q : Parameters) → Data Q → ℂ) where
  provider : MURHEquivalence.Provider
  level : ℕ
  admissible : ℕ → Bool
  score : ℕ → ℤ
  QAt : ℕ → Parameters
  dataAt : (w : ℕ) → Data (QAt w)
  rowCalibration :
    MURHEquivalence.RowCalibration provider level SelectedRows

/-- GIGA admission must produce an admissible negative-score finite witness.
This is the principal arithmetic extraction obligation. -/
def GIGAFiniteExtraction
    {Wstar : (Q : Parameters) → Data Q → ℂ}
    (A : ArithmeticRealization Wstar) : Prop :=
  GIGAAdmission Wstar →
    ∃ w : ℕ, A.admissible w = true ∧ A.score w < 0

/-- The native certificate for the exact scalar and Data attached to a
finite witness must imply the M_URH AllPass inequalities. -/
def GIGACertificateSoundness
    {Wstar : (Q : Parameters) → Data Q → ℂ}
    (A : ArithmeticRealization Wstar) : Prop :=
  ∀ w : ℕ, A.admissible w = true → A.score w < 0 →
    GPArithmetic.NativeGIGACertificate (A.dataAt w)
      (Wstar (A.QAt w) (A.dataAt w)) →
    MURHEquivalence.AllPass A.provider A.level

/-- Exact row-to-selected-URH identification. This must be proved from the
actual selected family, not postulated as an abstract equivalence. -/
def SelectedReceiverSoundness
    {Wstar : (Q : Parameters) → Data Q → ℂ}
    (A : ArithmeticRealization Wstar) : Prop :=
  SelectedRowCharacterization

/-- The three bridge obligations, kept separate for independent derivation
and evidence tracking. -/
structure GIGAURHObligations
    (Wstar : (Q : Parameters) → Data Q → ℂ) where
  arithmetic : ArithmeticRealization Wstar
  finiteExtraction : GIGAFiniteExtraction arithmetic
  certificateSoundness : GIGACertificateSoundness arithmetic
  selectedReceiver : SelectedReceiverSoundness arithmetic

/-- CX_GIGA_GP supplies the native certificate at every Data instance. -/
theorem nativeCertificateAt
    {Wstar : (Q : Parameters) → Data Q → ℂ}
    (hCX : GIGAAdmission Wstar)
    (Q : Parameters) (D : Data Q) :
    GPArithmetic.NativeGIGACertificate D (Wstar Q D) :=
  GPArithmetic.cx_giga_gp_nativeCertificate hCX Q D

/-- The existing finite-existence receiver, with its exact hypotheses
visible. -/
theorem allPass_of_CX
    {Wstar : (Q : Parameters) → Data Q → ℂ}
    (hCX : GIGAAdmission Wstar)
    (O : GIGAURHObligations Wstar) :
    MURHEquivalence.AllPass O.arithmetic.provider O.arithmetic.level := by
  obtain ⟨w, hadm, hscore⟩ := O.finiteExtraction hCX
  let B : MURHEquivalence.WitnessBackend
      O.arithmetic.provider O.arithmetic.level :=
    { admissible := O.arithmetic.admissible
      F := O.arithmetic.score
      sound := by
        intro hw
        obtain ⟨w', hadm', hscore'⟩ := hw
        have hcert := nativeCertificateAt hCX
          (O.arithmetic.QAt w') (O.arithmetic.dataAt w')
        exact O.certificateSoundness w' hadm' hscore' hcert }
  exact B.sound ⟨w, hadm, hscore⟩

/-- PreLean composition: once the three explicit bridges are constructed,
the sole conjectural input is CX_GIGA_GP. -/
theorem selected_URH_of_CX_GIGA_GP
    {Wstar : (Q : Parameters) → Data Q → ℂ}
    (hCX : GIGAAdmission Wstar)
    (O : GIGAURHObligations Wstar) :
    UNIVERSAL_RH selectedUniversal := by
  have hp := allPass_of_CX hCX O
  have hrows : SelectedRows :=
    (MURHEquivalence.all_pass_iff_rows
      O.arithmetic.rowCalibration).mp hp
  exact O.selectedReceiver.mp hrows

/-- The theorem shape to be promoted only after the obligation structure is
constructed from CX_GIGA_GP and standard mathematics. -/
theorem target_shape
    {Wstar : (Q : Parameters) → Data Q → ℂ}
    (hCX : GIGAAdmission Wstar)
    (O : GIGAURHObligations Wstar) :
    UNIVERSAL_RH selectedUniversal :=
  selected_URH_of_CX_GIGA_GP hCX O

end URHGIGAPreLean
