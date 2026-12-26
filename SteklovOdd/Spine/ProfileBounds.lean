import Spine.ModeTrial
import Spine.FullCosine
import Spine.SecantSupport

/-! The two-arc reciprocal defined by finite odd cosine polynomials alone.
The endpoint values are prescribed separately. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

theorem full_baseMode_mass (a : ℕ →₀ ℝ) :
    (∫ x in (0 : ℝ)..2 * Real.pi, (trigEval (baseMode 1 a) x) ^ 2) =
      Real.pi * ∑ l ∈ a.support, (a l) ^ 2 := by
  simp only [eval_baseMode]
  apply full_cosine_sum
  · intro i j h
    simp only [modeFreq, Nat.mul_one] at h
    omega
  · intro i
    simp [modeFreq]

/-- Every positive frequency costs at least its full-circle mass. -/
theorem mass_baseMode_le_energy {Γ : Set ℝ} (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi))
    (a : ℕ →₀ ℝ) :
    bdryL2 Γ (baseMode 1 a) ≤ dirichletEnergy (baseMode 1 a) := by
  let f (x : ℝ) := (trigEval (baseMode 1 a) x) ^ 2
  have hc : Continuous f := (continuous_pow 2).comp (analyticOnNhd_trigEval _).continuous
  have hi : IntegrableOn f (Set.Ico (0 : ℝ) (2 * Real.pi)) volume :=
    hc.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hb : bdryL2 Γ (baseMode 1 a) ≤ ∫ x in Set.Ico (0 : ℝ) (2 * Real.pi), f x :=
    setIntegral_mono_set hi (Filter.Eventually.of_forall fun x => sq_nonneg _)
      (Filter.Eventually.of_forall fun _ h => hΓ h)
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.two_pi_pos.le] at hb
  unfold f at hb
  rw [full_baseMode_mass] at hb
  rw [energy_baseMode_formula Nat.one_pos]
  refine hb.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) Real.pi_pos.le)
  intro i _
  exact le_mul_of_one_le_left (sq_nonneg _) (Nat.one_le_cast.mpr (le_modeFreq 1 i))

theorem one_le_oddCosInf {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    1 ≤ oddCosInf α := by
  apply le_csInf (oddCosValues_nonempty ha)
  rintro q ⟨a, hp, rfl⟩
  apply (le_div_iff₀ hp).mpr
  rw [one_mul]
  exact mass_baseMode_le_energy (fun _ hx => hx.1) a

/-- Only the interior uses the variational infimum. The reflected estimate
at the two endpoint fractions uses the values zero and one. -/
noncomputable def oddCosRecip (t : ℝ) : ℝ :=
  if t = 0 then 0 else if t = 1 then 1 else (oddCosInf t)⁻¹

theorem oddCosRecip_zero : oddCosRecip 0 = 0 := by simp [oddCosRecip]

theorem oddCosRecip_one : oddCosRecip 1 = 1 := by simp [oddCosRecip]

theorem oddCosRecip_interior {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    oddCosRecip α = (oddCosInf α)⁻¹ := by
  rw [oddCosRecip, if_neg ha.1.ne', if_neg ha.2.ne]

theorem oddCosRecip_bounds {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 < oddCosRecip α ∧ oddCosRecip α ≤ 1 := by
  rw [oddCosRecip_interior ha]
  have h := one_le_oddCosInf ha
  have hp := zero_lt_one.trans_le h
  exact ⟨inv_pos.mpr hp, (inv_le_one₀ hp).mpr h⟩

theorem oddCosRecip_support {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1)
    (hc : StrictConcaveOn ℝ (Set.Icc 0 1) oddCosRecip) :
    ∃ d s : ℝ, 0 < d ∧ 0 ≤ s ∧ d + s * α = oddCosRecip α ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, oddCosRecip t ≤ d + s * t := by
  apply affine_support_of_strictConcave hc oddCosRecip_zero ha
  rw [oddCosRecip_one]
  exact (oddCosRecip_bounds ha).2

end SteklovOdd
