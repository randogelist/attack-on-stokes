import PAdmissionOZI.Spine.Interfaces

namespace PAdmissionOZI

theorem irrationality_implies_transcendence
    (S : ObservableSystem)
    (hA0 : PolynomialObservableIrrationality S)
    (hComp : MinimalPolynomialComposition S) :
    PolynomialObservableTranscendence S := by
  intro f hf halg
  obtain ⟨g, hg, hzero⟩ := hComp f hf halg
  apply hA0 g hg
  refine ⟨0, 1, by norm_num, ?_⟩
  simpa [hzero]

theorem transcendence_implies_OZI
    (S : ObservableSystem)
    (hA1 : PolynomialObservableTranscendence S) :
    OZI S := by
  intro f hf hzero
  apply hA1 f hf
  simpa [hzero] using S.zero_algebraic

theorem OZI_implies_transcendence
    (S : ObservableSystem)
    (hOZI : OZI S)
    (hComp : MinimalPolynomialComposition S) :
    PolynomialObservableTranscendence S := by
  intro f hf halg
  obtain ⟨g, hg, hzero⟩ := hComp f hf halg
  exact (hOZI g hg) hzero

theorem OZI_iff_polynomialObservableTranscendence
    (S : ObservableSystem)
    (hComp : MinimalPolynomialComposition S) :
    OZI S ↔ PolynomialObservableTranscendence S := by
  constructor
  · intro hOZI
    exact OZI_implies_transcendence S hOZI hComp
  · exact transcendence_implies_OZI S

end PAdmissionOZI
