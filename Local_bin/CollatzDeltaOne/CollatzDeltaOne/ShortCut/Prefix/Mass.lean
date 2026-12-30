import CollatzDeltaOne.ShortCut.Prefix.main
import CollatzDeltaOne.MassCriterion

/-! Independent comparisons with the project's rational inverse layers.
No new estimates on those layers are assumed. -/
namespace CollatzDeltaOne.ShortCut.Prefix
open Filter Topology
set_option autoImplicit false

theorem exact_mass :
    Exact allStarts ↔ CollatzDeltaOne.FiniteMassCriterion :=
  CollatzDeltaOne.ShortCut.Prefix.main.symm.trans CollatzDeltaOne.explicit_iff_finite

theorem odd_exact_mass :
    Exact oddStarts ↔ CollatzDeltaOne.FiniteMassCriterion :=
  odd_exact.symm.trans CollatzDeltaOne.explicit_iff_finite

def MassFloor : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ d : ℕ, ∃ t : ℕ, d ≤ t ∧ (1:ℚ)/m ≤ finiteMass t

private theorem floor_cast (m t : ℕ) :
    (1:ℚ)/m ≤ finiteMass t ↔ (1:ℝ)/m ≤ Inverse.mass t := by
  rw [← Rat.cast_le (K := ℝ)]
  simp only [Rat.cast_div,Rat.cast_one,Rat.cast_natCast,cast_finiteMass]

theorem blocks_iff_mass : JointBlocks ↔ MassFloor := by
  obtain ⟨A,ha,_,hu,hf⟩ := CollatzDeltaOne.density_limit
  rw [← positive_joint]
  constructor
  · rintro ⟨δ,hd,_,hδ⟩
    change Tendsto share atTop (𝓝 δ) at hδ
    have he : δ * drift = A :=
      (eq_div_iff drift_pos.ne').mp (tendsto_nhds_unique hδ hf)
    have hA : 0 < A := (mul_pos hd drift_pos).trans_eq he
    obtain ⟨m,hm⟩ := exists_nat_gt (1/A)
    have hm' : (0:ℝ) < m := (div_pos (by norm_num : (0:ℝ) < 1) hA).trans hm
    have hs : (1:ℝ)/m < A := by
      apply (div_lt_iff₀ hm').mpr
      rw [mul_comm A]
      exact (div_lt_iff₀ hA).mp hm
    refine ⟨m,Nat.cast_pos.mp hm',?_⟩
    intro d
    obtain ⟨t,ht,hh⟩ := ((eventually_ge_atTop d).and (ha.eventually (lt_mem_nhds hs))).exists
    exact ⟨t,ht,(floor_cast m t).mpr (le_of_lt hh)⟩
  · rintro ⟨m,hm,h⟩
    have hw : (1:ℝ)/m ≤ A := by
      by_contra! hlt
      obtain ⟨N,hN⟩ := eventually_atTop.1 (ha.eventually (gt_mem_nhds hlt))
      obtain ⟨t,ht,he⟩ := h N
      exact (not_lt_of_ge ((floor_cast m t).mp he)) (hN t ht)
    have hA : 0 < A := lt_of_lt_of_le (by positivity) hw
    exact ⟨A/drift,div_pos hA drift_pos,hu,hf⟩

end CollatzDeltaOne.ShortCut.Prefix
