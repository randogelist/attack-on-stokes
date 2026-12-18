import PAdmissionOZI.Spine.StrongToWeak
import PAdmissionOZI.Spine.WeakToIrrational
import PAdmissionOZI.Spine.TranscendenceReceiver

namespace PAdmissionOZI

theorem OZI_of_strongKGRH
    (S : ObservableSystem)
    (hC : StrongKGRHCofinal S)
    (hPNT : PNTAbelianProvider S)
    (hComp : MinimalPolynomialComposition S) :
    OZI S := by
  have hB : WeakKingsCofinal S :=
    strongKGRH_implies_weakKings S hC
  have hA0 : PolynomialObservableIrrationality S :=
    weakKings_implies_polynomialIrrationality S hB hPNT
  have hA1 : PolynomialObservableTranscendence S :=
    irrationality_implies_transcendence S hA0 hComp
  exact transcendence_implies_OZI S hA1

/-- Full conditional receiver from the literal zero-free KGRH CX.
    The analytic upgrade is separated from the CX so that the only
    conjectural input remains zero-free cofinal continuation. -/
theorem OZI_of_zeroFreeStrongKGRH
    (S : ObservableSystem)
    (hC0 : StrongKGRHZeroFreeCofinal S)
    (hPNT : PNTAbelianProvider S)
    (hComp : MinimalPolynomialComposition S) :
    OZI S := by
  have hC1 : StrongKGRHCofinal S :=
    strongKGRHAnalyticUpgrade_of_cofinal S hC0
      (strongKGRHAnalyticUpgrade_of_initialIdentity S)
  exact OZI_of_strongKGRH S hC1 hPNT hComp

end PAdmissionOZI
