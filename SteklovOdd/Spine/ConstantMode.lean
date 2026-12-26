import Spine.FourierCancel
import Spine.ArcRotation
import Spine.ModeEval

/-! The constant vector in the real upper trial family. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

noncomputable def oneMode : TrigPoly := (Finsupp.single 0 1, 0)

theorem eval_oneMode (x : ℝ) : trigEval oneMode x = 1 := by
  simp [trigEval, oneMode]

theorem energyPair_oneMode (p : TrigPoly) : energyPair oneMode p = 0 := by
  rw [energyPair_comm]
  simp [energyPair, oneMode]

theorem energy_oneMode : dirichletEnergy oneMode = 0 := by
  rw [← energyPair_self, energyPair_oneMode]

theorem mass_oneMode_pos {Γ : Set ℝ} (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi))
    {p : TrigPoly} (hp : 0 < bdryL2 Γ p) : 0 < bdryL2 Γ oneMode := by
  have hpos : 0 < volume Γ := by
    apply pos_iff_ne_zero.mpr
    intro hz
    have hr : volume.restrict Γ = 0 := Measure.restrict_eq_zero.mpr hz
    simp [bdryL2, hr] at hp
  apply mass_pos_of_trigEval_ne_zero hΓ hpos
  intro h
  exact one_ne_zero ((eval_oneMode 0).symm.trans (congrFun h 0))

private theorem massPair_oneMode_integral (α : ℝ) (m : ℕ) (p : TrigPoly) :
    massPair (symArcs α m) oneMode p =
      ∫ x in (0 : ℝ)..2 * Real.pi, diskDensity (symArcs α m) x * trigEval p x := by
  have hs : symArcs α m ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) := fun _ hx => hx.1
  rw [diskDensity_mul_integral hs (measurableSet_symArcs α m) (trigEval p)]
  simp only [massPair, eval_oneMode, one_mul]

/-- Rotating by one arc fixes the boundary density and negates the base
trace. The resulting signed weight has zero moments below frequency r. -/
private theorem oneMode_moments (α : ℝ) {r j : ℕ} (hj : j < r) (a : ℕ →₀ ℝ) :
    (∫ x in (0 : ℝ)..2 * Real.pi,
      diskDensity (symArcs α (2 * r)) x * trigEval (baseMode r a) x * Real.cos (j * x)) = 0 ∧
    (∫ x in (0 : ℝ)..2 * Real.pi,
      diskDensity (symArcs α (2 * r)) x * trigEval (baseMode r a) x * Real.sin (j * x)) = 0 := by
  have hr : 0 < r := (Nat.zero_le j).trans_lt hj
  have hm : 0 < 2 * r := Nat.mul_pos (Nat.succ_pos 1) hr
  have he : Even (2 * r) := ⟨r, two_mul r⟩
  have hi := trialColumn_integrable (diskDensity_integrable (measurableSet_symArcs α (2 * r)))
    (baseMode r a)
  refine weighted_antitrig_zero hm hi ?_ he (mul_lt_mul_of_pos_left hj (Nat.succ_pos 1))
  intro x
  simp only [diskDensity_symArcs_periodic α hm x, eval_baseMode_anti hr a x, mul_neg]

theorem massPair_oneMode_baseMode (α : ℝ) {r : ℕ} (hr : 0 < r) (a : ℕ →₀ ℝ) :
    massPair (symArcs α (2 * r)) oneMode (baseMode r a) = 0 := by
  rw [massPair_oneMode_integral]
  simpa only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] using (oneMode_moments α hr a).1

theorem massPair_oneMode_cosMode (α : ℝ) {r j : ℕ} (hj : j < r) (a : ℕ →₀ ℝ) :
    massPair (symArcs α (2 * r)) oneMode (cosMode r a j) = 0 := by
  rw [massPair_oneMode_integral]
  simp only [eval_cosMode hj a]
  simpa only [mul_assoc] using (oneMode_moments α hj a).1

theorem massPair_oneMode_sinMode (α : ℝ) {r j : ℕ} (hj : j < r) (a : ℕ →₀ ℝ) :
    massPair (symArcs α (2 * r)) oneMode (sinMode r a j) = 0 := by
  rw [massPair_oneMode_integral]
  simp only [eval_sinMode hj a]
  simpa only [mul_assoc] using (oneMode_moments α hj a).2

end SteklovOdd
