import Spine.BondSiegelLocalBranch
import Mathlib.Topology.Order.IntermediateValue

namespace IsingMatching

theorem LOCAL_HOMOTOPY_FIBER_EXISTS
    (F : ℝ → ℝ) (a b z : ℝ)
    (hab : a ≤ b)
    (hc : ContinuousOn F (Set.Icc a b))
    (hm : StrictMonoOn F (Set.Icc a b))
    (hb : F b = 0)
    (hz : z ∈ Set.Icc 0 1) :
    ∃ x ∈ Set.Icc a b, F x = (1-z)*F a := by
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hb_mem : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  have hFa : F a ≤ 0 := by
    have h := hm.monotoneOn ha_mem hb_mem hab
    linarith
  have ht : (1-z)*F a ∈ Set.Icc (F a) (F b) := by
    rw [hb]
    constructor
    · nlinarith [mul_nonneg hz.1 (neg_nonneg.mpr hFa)]
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hz.2) hFa
  exact intermediate_value_Icc hab hc ht

noncomputable def localHomotopyBranch
    (F : ℝ → ℝ) (a b : ℝ)
    (hab : a ≤ b)
    (hc : ContinuousOn F (Set.Icc a b))
    (hm : StrictMonoOn F (Set.Icc a b))
    (hb : F b = 0) (z : ℝ) : ℝ :=
  if hz : z ∈ Set.Icc 0 1 then
    Classical.choose (LOCAL_HOMOTOPY_FIBER_EXISTS F a b z hab hc hm hb hz)
  else a

theorem LOCAL_HOMOTOPY_BRANCH_SPEC
    (F : ℝ → ℝ) (a b : ℝ)
    (hab : a ≤ b)
    (hc : ContinuousOn F (Set.Icc a b))
    (hm : StrictMonoOn F (Set.Icc a b))
    (hb : F b = 0) (z : ℝ) (hz : z ∈ Set.Icc 0 1) :
    localHomotopyBranch F a b hab hc hm hb z ∈ Set.Icc a b ∧
    F (localHomotopyBranch F a b hab hc hm hb z) = (1-z)*F a := by
  unfold localHomotopyBranch
  rw [dif_pos hz]
  exact Classical.choose_spec (LOCAL_HOMOTOPY_FIBER_EXISTS F a b z hab hc hm hb hz)

end IsingMatching
