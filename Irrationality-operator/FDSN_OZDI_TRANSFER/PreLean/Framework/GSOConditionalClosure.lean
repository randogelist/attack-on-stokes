import FDSN_OZDI_TRANSFER.PreLean.Framework.AnalyticalArithmeticClosure

/-!
# Generalized SOLOBOLO: conditional analytical closure

This module exposes the exact soft-conditional interface:

* equality of all polarized GP/AHVR moment kernels;
* transport of the arithmetic P-functional to the AHVR spectral response;
* RH/cofinal-QQRH relation-sensitive spectral annihilation;
* the existing natural-index OZDI ↔ P-functional receiver.

The moment-kernel equality and the P-functional pairing transport are kept
as distinct fields. In particular, equality of moments alone is not silently
treated as a proof of relation-sensitive annihilation.

No new axiom or sorry is introduced. All unresolved mathematics appears
as explicit structure data or theorem hypotheses.
-/

noncomputable section

namespace FDSNOZDITransfer.PreLean.GSOConditionalClosure

open CX01OZDI
open FDSNOZDITransfer.PreLean
open FDSNOZDITransfer.PreLean.SelectedAX
open FDSNOZDITransfer.PreLean.AnalyticalArithmeticClosure

/-- Lean-facing Generalized SOLOBOLO interface.

moment_intertwining records equality of every polarized moment-kernel
entry. spectralResponse_eq_PFunctional is the additional P-coherence
pairing identity needed to transport the numerical P-functional. The
positive-contraction/cyclic-Hilbert realization is a construction task for
an instance of this interface; it is not asserted by this structure. -/
structure GeneralizedSOLOBOLO where
  Coordinate : Type
  gpMoment : ℕ → Coordinate → Coordinate → ℂ
  ahvrMoment : ℕ → Coordinate → Coordinate → ℂ
  moment_intertwining :
    ∀ (r : ℕ) (i j : Coordinate),
      gpMoment r i j = ahvrMoment r i j
  spectralResponse : Poly → ℂ → ℂ
  spectralResponse_eq_PFunctional :
    ∀ (P : Poly) (z : ℂ),
      spectralResponse P z = PFunctional P z

/-- The outstanding RH-dependent analytical statement, expressed on the
AHVR spectral side. This is deliberately separate from Generalized
SOLOBOLO: moment transport does not itself imply relation annihilation. -/
def RHGSO_SpectralAnnihilation (G : GeneralizedSOLOBOLO) : Prop :=
  ∀ (I : Inputs),
    I.classicalRH →
    CofinalQQRH →
    I.finiteArithmetic →
    ∀ (P : Poly), Relation P →
      ∀ z : ℂ, G.spectralResponse P z = 0

/-- Spectral annihilation transports to the canonical P-functional
annihilation property by the explicit Generalized SOLOBOLO pairing field. -/
theorem functionalAnnihilation_of_GSO_spectralAnnihilation
    (G : GeneralizedSOLOBOLO)
    (hSpectral : RHGSO_SpectralAnnihilation G)
    (I : Inputs)
    (hRH : I.classicalRH)
    (hCofinal : CofinalQQRH)
    (hFinite : I.finiteArithmetic) :
    FunctionalAnnihilation := by
  intro P hP z
  rw [← G.spectralResponse_eq_PFunctional P z]
  exact hSpectral I hRH hCofinal hFinite P hP z

/-- Conditional OZDI closure with RH and cofinal QQRH displayed
separately. The proof uses the existing natural-index structural receiver. -/
theorem ozdi_of_GSO_RH_cofinalQQRH
    (G : GeneralizedSOLOBOLO)
    (hSpectral : RHGSO_SpectralAnnihilation G)
    (I : Inputs)
    (hRH : I.classicalRH)
    (hCofinal : CofinalQQRH)
    (hFinite : I.finiteArithmetic) :
    _root_.OZDI.Statement :=
  (FDSNOZDITransfer.PreLean.ozdi_iff_functionalAnnihilation).2
    (functionalAnnihilation_of_GSO_spectralAnnihilation
      G hSpectral I hRH hCofinal hFinite)

/-- Main conditional capstone. Cofinal QQRH is supplied by the existing
RH equivalence and is therefore not a second independent conjectural input. -/
theorem ozdi_of_GSO_and_RH
    (G : GeneralizedSOLOBOLO)
    (hSpectral : RHGSO_SpectralAnnihilation G)
    (I : Inputs) :
    _root_.OZDI.Statement :=
  ozdi_of_GSO_RH_cofinalQQRH
    G hSpectral I I.classicalRH
    (cofinalQQRH_from_RH I) I.finiteArithmetic

#check GeneralizedSOLOBOLO
#check RHGSO_SpectralAnnihilation
#check functionalAnnihilation_of_GSO_spectralAnnihilation
#check ozdi_of_GSO_RH_cofinalQQRH
#check ozdi_of_GSO_and_RH

#print axioms functionalAnnihilation_of_GSO_spectralAnnihilation
#print axioms ozdi_of_GSO_RH_cofinalQQRH
#print axioms ozdi_of_GSO_and_RH

end FDSNOZDITransfer.PreLean.GSOConditionalClosure
