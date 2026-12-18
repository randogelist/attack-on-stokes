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

end PAdmissionOZI
