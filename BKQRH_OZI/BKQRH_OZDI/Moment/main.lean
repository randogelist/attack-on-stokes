import BKQRH_OZDI.Moment.Spine.Detection
-- Pending native adapters:
-- 1. Polynomial Dirichlet coefficient extraction and functional independence.
-- 2. Absolute summability and normalized extremal atom convergence.
-- 3. AHVRPNT native moment domination (OPEN, not a derived theorem).
-- Do not infer OZDI from these elementary lemmas alone.
#print axioms BKQRH_OZDI.Moment.moment_zero
#print axioms BKQRH_OZDI.Moment.moment_succ
#print axioms BKQRH_OZDI.Moment.domination_contradiction

namespace BKQRH_OZDI.Moment
open BKQ BKQ.RHRamanujan
-- Explicit conditional interface: native moment construction remains open.
def CX_MOMENT_DOMINATION (GR : Prop) (U : OZDI.ZeroFamily) : Prop :=
  GR → OZDI.URH U → AllOddIrrational →
    ∀ P : Phase.Probe, P ≠ 0 → Phase.value P = 0 →
      ∃ v a e d : ℝ, |v-a| ≤ e ∧ |v| ≤ d ∧ e+d < |a|
theorem extension_of_moment (GR : Prop) (U : OZDI.ZeroFamily)
    (hg : GR) (hu : OZDI.URH U) (hc : CX_MOMENT_DOMINATION GR U) :
    BKQRH_EXTENSION := by
  intro ho
  change Function.Injective (MvPolynomial.aeval OZDI.jet)
  intro P Q he
  by_contra hn
  have hp : P-Q ≠ 0 := sub_ne_zero.mpr hn
  have hz : Phase.value (P-Q) = 0 := by
    change MvPolynomial.aeval OZDI.jet (P-Q) = 0
    rw [map_sub, he, sub_self]
  obtain ⟨v,a,e,d,h1,h2,h3⟩ := hc hg hu ho (P-Q) hp hz
  exact domination_contradiction v a e d h1 h2 h3
theorem moment_ozi_iff_ozdi (GR : Prop) (U : OZDI.ZeroFamily)
    (hg : GR) (hu : OZDI.URH U) (hc : CX_MOMENT_DOMINATION GR U) :
    AllOddIrrational ↔ OZDI.Statement :=
  OZI_IFF_OZDI (extension_of_moment GR U hg hu hc)
theorem moment_residue_cover (GR : Prop) (U : OZDI.ZeroFamily)
    (hg : GR) (hu : OZDI.URH U) (hc : CX_MOMENT_DOMINATION GR U) :
    Stage2.CX_RESIDUE_COVER GR U :=
  Stage2.residue_cover_of_extension GR U (extension_of_moment GR U hg hu hc)
theorem moment_bkqrh (D : CanonicalBKQROddData)
    (GR : Prop) (U : OZDI.ZeroFamily)
    (hg : GR) (hu : OZDI.URH U) (hc : CX_MOMENT_DOMINATION GR U) :
    CX_BKQRH ↔ RHZeta ∧ OZDI.Statement :=
  equivalence D (extension_of_moment GR U hg hu hc)
end BKQRH_OZDI.Moment
#print axioms BKQRH_OZDI.Moment.extension_of_moment
#print axioms BKQRH_OZDI.Moment.moment_ozi_iff_ozdi
#print axioms BKQRH_OZDI.Moment.moment_residue_cover
#print axioms BKQRH_OZDI.Moment.moment_bkqrh
