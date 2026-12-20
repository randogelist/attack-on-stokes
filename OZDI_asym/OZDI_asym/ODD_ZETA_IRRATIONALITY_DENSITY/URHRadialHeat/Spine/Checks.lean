import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHRadialHeat.Spine.Relative

/-! Boundary cases and signs for the heat and spectral calculations. -/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.RadialHeat

open Filter
open scoped Topology

namespace Checks

theorem origin : sites 0 = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨j,p⟩ h
  obtain ⟨hj, hp⟩ := (mem_sites 0 j p).mp h
  rw [mul_zero] at hp
  exact (mul_pos (Nat.cast_pos.mpr hj) p.property.log_pos).not_ge hp

theorem kernel_center (t : ℝ) : shortKernel t 0 = t * Real.exp (-t) := by
  have he : (∑ q ∈ Finset.range (⌊32*t⌋₊+1), kernelTerm t 0 q) = 1 := by
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))]
    · simp [kernelTerm]
    · intro q _ hq
      simp [kernelTerm, zero_pow hq]
  rw [shortKernel, he, mul_one, sub_zero]

/-- A zero with centered coordinate 1/4+i is missed by each of
the first four dilations and detected by the fifth. -/
theorem fifth :
    (∀ j : ℕ, j ≤ 4 → (pole j (1/4 + Complex.I)).re ≤ 0) ∧
      0 < (pole 5 (1/4 + Complex.I)).re := by
  constructor
  · intro j hj
    have hu : (j : ℝ) ≤ 4 := by exact_mod_cast hj
    rw [← not_lt, pole_re_pos_iff]
    norm_num [Complex.normSq_apply]
    <;> linarith
  · rw [pole_re_pos_iff]
    norm_num [Complex.normSq_apply]

theorem central (j : ℕ) : pole j 0 = 0 := by simp [pole]

theorem equal_fields (T : Type) [Field T] [NumberField T] (n : ℕ) :
    samples (contrast T T) n = 0 ∧ finiteSamples (contrast T T) n = 0 := by
  have he : contrast T T = 0 := by funext p; simp [contrast]
  rw [he, samples, finiteSamples, readWith_zero, readWith_zero]
  exact ⟨rfl,rfl⟩

theorem empty_block (P : ℕ → ℝ) (N : ℕ) : blockScore P N 0 = 0 := by
  refine le_antisymm (blockScore_le le_rfl ?_) (blockScore_nonneg _ _ _)
  intro k hk hk'
  exact False.elim (Nat.not_succ_le_zero _ (hk.trans hk'))

#print axioms fifth
#print axioms kernel_center
#print axioms equal_fields

end Checks

end Secondgen.Admission.OddURH.RadialHeat

end
