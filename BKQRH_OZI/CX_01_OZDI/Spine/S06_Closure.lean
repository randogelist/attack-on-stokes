import CX_01_OZDI.Spine.S05_CX01Admission
namespace CX01OZDI
-- Conditional assembly; every bridge is explicit and still requires proof.
theorem closure (hmin : MinimalRelationBridge) (hsep : SeparationBridge)
    (hsum : SummabilityBridge)
    (hrec : RecoveryBridge) (hrig : FunctionalRigidity) : OZDI.Statement := by
  by_contra hn
  obtain ⟨p, _, hp, hg⟩ := hmin hn
  obtain ⟨n, hne⟩ := hsep p hg
  exact hne (hrec hsum hrig p hp n)
end CX01OZDI

namespace CX01OZDI
theorem closure_bounded (hm : MinimalRelationBridge) (hs : SeparationBridge)
    (hb : SummabilityBridge) (he : BoundaryEstimateBridge)
    (ha : BoundaryBounded) : OZDI.Statement := by
  by_contra hn
  obtain ⟨p, _, hp, hg⟩ := hm hn
  obtain ⟨n, hne⟩ := hs p hg
  exact hne (coefficient_zero_of_bounded he hb ha p hp n)
end CX01OZDI
