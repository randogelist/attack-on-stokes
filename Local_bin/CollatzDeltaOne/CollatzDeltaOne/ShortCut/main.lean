import CollatzDeltaOne.ShortCut.Inputs
import CollatzDeltaOne.Spine.Witness

/-!
The numeric claim and the original r7 target. The two remaining
formal obligations are declared in Inputs. No new axioms are added.
-/
namespace CollatzDeltaOne.ShortCut
open Filter Topology
set_option autoImplicit false

theorem from_node {y : ℕ} (hy : y ∈ Inverse.layer cutDepth)
    (hg : 131/1000 ≤ score rank y) (hc : ComparisonAt y) :
    ∃ᶠ t : ℕ in atTop, credit cutDepth ≤ Inverse.weight t :=
  frequent_credit hy (continuation (score_transfer hg hc))

theorem stronger (hs : Seed) (hc : LateControl) :
    ∃ δ : ℝ, credit cutDepth / (4*drift) ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨y,hy,hg⟩ := node_of_seed hs
  exact improved (from_node hy hg (hc y hy hg))

theorem main (hs : Seed) (hc : LateControl) :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY := by
  obtain ⟨y,hy,hg⟩ := node_of_seed hs
  exact explicit_of_credit (from_node hy hg (hc y hy hg))

theorem positive (hs : Seed) (hc : LateControl) :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY :=
  forget_bound (main hs hc)

theorem ordinary (hs : Seed) (hc : LateControl) : WitnessBound :=
  finite_witness (main hs hc)

end CollatzDeltaOne.ShortCut
