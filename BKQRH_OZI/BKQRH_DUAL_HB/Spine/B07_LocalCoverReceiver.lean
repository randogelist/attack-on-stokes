import BKQRH_DUAL_HB.Spine.B05_LocalEnergy
import BKQRH_DUAL_HB.Spine.B06_EnergyExclusion

noncomputable section
namespace BKQRHDualHB
open CX01OZDI

def LocalCover (U : OZDI.ZeroFamily) : Prop :=
  ∀ p : Poly, RRMinimal p → ∀ n : ℕ, 0 < localEnergy p n →
    ∃ L : U.Object,
      U.zero L ((1 / 2 : ℂ) + (displacement (localEnergy p n) : ℂ))

theorem local_cover_to_ozdi (U : OZDI.ZeroFamily)
    (hu : OZDI.URH U) (hc : LocalCover U) : OZDI.Statement := by
  by_contra hn
  obtain ⟨p, hp⟩ := rr_minimal_exists hn
  obtain ⟨n, he⟩ := minimal_localEnergy_pos p hp
  have hz := energy_exclusion U hu (localEnergy p n)
    (localEnergy_nonneg p n) (hc p hp n)
  exact (ne_of_gt he) hz

end BKQRHDualHB
#print axioms BKQRHDualHB.local_cover_to_ozdi

namespace BKQRHDualHB
open CX01OZDI

theorem local_cover_of_ozdi (U : OZDI.ZeroFamily)
    (h : OZDI.Statement) : LocalCover U := by
  intro p hp n he
  exact False.elim (hp.1 (relation_zero_of_ozdi h p hp.2.1))

theorem local_cover_iff_ozdi (U : OZDI.ZeroFamily)
    (hu : OZDI.URH U) : LocalCover U ↔ OZDI.Statement :=
  ⟨local_cover_to_ozdi U hu, local_cover_of_ozdi U⟩

end BKQRHDualHB
#print axioms BKQRHDualHB.local_cover_iff_ozdi
