import SCBConservation.Link.main
import PNorm.SCBAnalysis.main

/-!
Optional PNorm projection. None of the coding, realization or infinite
budget assumptions enter the physical theorem in Link.main.
-/
set_option autoImplicit false
namespace SCBConservation.Link
open PNorm.SCBAnalysis

theorem joint (P : Presentation) (C : Scheme)
    (L : Unconditional.ConstructibleCase) (sound : CompactSound P.D C)
    (h : Proves ZFC_CH P.S) {S : Spectrum} (coding : PrefixData S) (R : Receiver)
    (flow : NativeRealization S) (pass237 : S.passesOften) :
    Proves ZFC P.S ∧ SCBGoal01.SCB ∧ NativeVisits S ∧ ¬ SCBGoal01.NSE_global ∧
      PNorm.P ≠ PNorm.NP ∧ R.density = 0 := by
  obtain ⟨hz, hs, _⟩ := SCBConservation.Link.main P C L sound h
  exact ⟨hz, hs, PNorm.SCBAnalysis.main coding R flow pass237 hs⟩

end SCBConservation.Link

#print axioms SCBConservation.Link.joint
