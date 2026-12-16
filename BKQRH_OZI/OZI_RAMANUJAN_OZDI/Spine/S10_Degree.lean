import OZI_RAMANUJAN_OZDI.Spine.S09_SeparationAudit
open BKQRH_OZDI.FourierCertificate
namespace OZI_RAMANUJAN_OZDI
def DegreeFree (d : ℕ) : Prop :=
  ∀ P : Probe, P ≠ 0 → P.totalDegree ≤ d → value P ≠ 0
theorem relationFree_iff_degree : RelationFree ↔ ∀ d, DegreeFree d := by
  constructor
  · intro h d P hp _
    exact h P hp
  · intro h P hp
    exact h P.totalDegree P hp le_rfl
end OZI_RAMANUJAN_OZDI
