import Spine.ProfileBounds

/-! Extract the first two modes with weights chosen to make the residual
energy estimate exact at physical frequencies one and three. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

noncomputable def weightedHead (a : ℕ →₀ ℝ) : ℕ →₀ ℝ :=
  Finsupp.single 0 (4 / 5 * a 0) + Finsupp.single 1 (2 / 5 * a 1)

noncomputable def headCost (a : ℕ →₀ ℝ) : ℝ :=
  Real.pi * (4 / 5 * (a 0) ^ 2 + 6 / 5 * (a 1) ^ 2)

theorem weightedHead_zero (a : ℕ →₀ ℝ) : weightedHead a 0 = 4 / 5 * a 0 := by
  simp [weightedHead, Finsupp.single_apply]

theorem weightedHead_one (a : ℕ →₀ ℝ) : weightedHead a 1 = 2 / 5 * a 1 := by
  simp [weightedHead, Finsupp.single_apply]

theorem weightedHead_vanish (a : ℕ →₀ ℝ) {i : ℕ} (hi : 2 ≤ i) :
    weightedHead a i = 0 := by
  have h₀ : 0 ≠ i := by omega
  have h₁ : 1 ≠ i := by omega
  simp [weightedHead, Finsupp.single_apply, h₀, h₁]

theorem weightedHead_support (a : ℕ →₀ ℝ) :
    (weightedHead a).support ⊆ Finset.range 2 := by
  intro i hi
  apply Finset.mem_range.mpr
  by_contra hn
  exact Finsupp.mem_support_iff.mp hi (weightedHead_vanish a (le_of_not_gt hn))

theorem weightedHead_split (a : ℕ →₀ ℝ) (x : ℝ) :
    trigEval (baseMode 1 a) x = trigEval (baseMode 1 (weightedHead a)) x +
      trigEval (baseMode 1 (a - weightedHead a)) x := by
  let g (i : ℕ) (b : ℝ) := b * Real.cos ((modeFreq 1 i : ℝ) * x)
  have he (u v : ℕ →₀ ℝ) : (u + v).sum g = u.sum g + v.sum g :=
    Finsupp.sum_add_index' (h := g) (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
  simp only [eval_baseMode]
  change a.sum g = (weightedHead a).sum g + (a - weightedHead a).sum g
  rw [← he, add_comm, sub_add_cancel]

theorem weightedHead_energy (a : ℕ →₀ ℝ) :
    headCost a + 5 * (∫ x in (0 : ℝ)..2 * Real.pi,
      (trigEval (baseMode 1 (a - weightedHead a)) x) ^ 2) ≤
        dirichletEnergy (baseMode 1 a) := by
  let s := a.support ∪ ((a - weightedHead a).support ∪ Finset.range 2)
  have ha : a.support ⊆ s := Finset.subset_union_left
  have hr : (a - weightedHead a).support ⊆ s :=
    Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right
  let g (i : ℕ) := (if i = 0 then 4 / 5 * (a 0) ^ 2 else 0) +
    (if i = 1 then 6 / 5 * (a 1) ^ 2 else 0)
  have hg : (∑ i ∈ s, g i) = 4 / 5 * (a 0) ^ 2 + 6 / 5 * (a 1) ^ 2 := by
    have h₀ : 0 ∈ s := by simp [s]
    have h₁ : 1 ∈ s := by simp [s]
    simp [g, Finset.sum_add_distrib, h₀, h₁]
  have e₁ : (∑ i ∈ a.support, (modeFreq 1 i : ℝ) * (a i) ^ 2) =
      ∑ i ∈ s, (modeFreq 1 i : ℝ) * (a i) ^ 2 :=
    Finsupp.sum_of_support_subset a ha (fun i b => (modeFreq 1 i : ℝ) * b ^ 2) (by simp)
  have e₂ : (∑ i ∈ (a - weightedHead a).support, ((a - weightedHead a) i) ^ 2) =
      ∑ i ∈ s, ((a - weightedHead a) i) ^ 2 :=
    Finsupp.sum_of_support_subset _ hr (fun _ b => b ^ 2) (by simp)
  rw [headCost, full_baseMode_mass, energy_baseMode_formula Nat.one_pos, e₁, e₂,
    mul_left_comm (5 : ℝ) Real.pi, ← mul_add, ← hg, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) Real.pi_pos.le
  intro i _
  rw [Finsupp.sub_apply]
  by_cases h₀ : i = 0
  · subst i
    rw [weightedHead_zero, show modeFreq 1 0 = 1 from rfl, Nat.cast_one]
    rw [g, if_pos rfl, if_neg (by decide : (0 : ℕ) ≠ 1), add_zero]
    exact le_of_eq (by ring)
  by_cases h₁ : i = 1
  · subst i
    rw [weightedHead_one, show modeFreq 1 1 = 3 from rfl, Nat.cast_ofNat]
    rw [g, if_neg (by decide : (1 : ℕ) ≠ 0), if_pos rfl, zero_add]
    exact le_of_eq (by ring)
  have hi : 2 ≤ i := by omega
  have hn : 5 ≤ modeFreq 1 i := by
    simp only [modeFreq, Nat.mul_one]
    omega
  have h : (5 : ℝ) ≤ modeFreq 1 i := by
    simpa only [Nat.cast_ofNat] using (Nat.cast_le.mpr hn : ((5 : ℕ) : ℝ) ≤ modeFreq 1 i)
  simp only [g, if_neg h₀, if_neg h₁, zero_add, weightedHead_vanish a hi, sub_zero]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

end SteklovOdd
