import PAdmissionOZI.Spine.Interfaces

namespace PAdmissionOZI

theorem weakKings_implies_polynomialIrrationality
    (S : ObservableSystem)
    (hB : WeakKingsCofinal S)
    (hPNT : PNTAbelianProvider S) :
    PolynomialObservableIrrationality S := by
  intro f hf hrat
  rcases hrat with ⟨a, q, hq, hvalue⟩
  obtain ⟨J, hJ2, hfactorial⟩ :=
    hPNT.factorial.eventually_dvd_factorial q hq
  obtain ⟨j, hj, hzero⟩ := hB f hf J hJ2
  have hdiv : q ∣ Nat.factorial j := hfactorial j hj
  have hone :=
    hPNT.rationalPhaseLimit f hf j a q hq hdiv hvalue
  have hEq : (0 : ℂ) = 1 :=
    tendsto_nhds_unique hzero hone
  exact zero_ne_one hEq

end PAdmissionOZI
