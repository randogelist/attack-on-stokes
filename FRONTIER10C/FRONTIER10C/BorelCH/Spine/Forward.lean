import FRONTIER10C.BorelCH.Spine.Fusion
import FRONTIER10C.BorelCH.Spine.Witness

namespace FRONTIER10C.BorelCH

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- All members are Borel. They may overlap. -/
def CoverPrinciple (I J : Type) [TopologicalSpace I] [DiscreteTopology I] : Prop :=
  ∀ U : J → Set (W I),
    (∀ j, @MeasurableSet (W I) (borel (W I)) (U j)) →
    (∀ x, ∃ j, x ∈ U j) → CoverCopy U

/-- The colors have no topology or measurable structure. -/
def ColorPrinciple (I J : Type) [TopologicalSpace I] [DiscreteTopology I] : Prop :=
  ∀ c : W I → J,
    (∀ j, @MeasurableSet (W I) (borel (W I)) {x | c x = j}) →
    CoverCopy (fun j => {x | c x = j})

variable {I J : Type} [TopologicalSpace I] [DiscreteTopology I]

theorem colors_of_cover (h : CoverPrinciple I J) : ColorPrinciple I J := by
  intro c hc
  exact h (fun j => {x | c x = j}) hc (fun x => ⟨c x, rfl⟩)

/-- Only the surviving member needs a closed representation. -/
theorem cover_of_small (hI : Cardinal.mk I = Cardinal.aleph 2)
    (hJ : Cardinal.mk J ≤ Cardinal.aleph 1) : CoverPrinciple I J := by
  classical
  intro U hU hcov
  obtain ⟨j, hj⟩ := free_member hJ (univ_not_captured hI) U (fun x _ => hcov x)
  obtain ⟨F, hF, hproj⟩ := borel_witness (E := U j) (hU j)
  have hsel : ∀ x ∈ U j, ∃ w, (x, w) ∈ F := fun x => (hproj x).mp
  choose! w hw using hsel
  obtain ⟨e, he, ht⟩ := fuse (A := U j) hI hj hF w hw
  exact copy_of_prefix (U := U) (j := j) he (fun x => (hproj (e x)).mpr (ht x))

end FRONTIER10C.BorelCH
