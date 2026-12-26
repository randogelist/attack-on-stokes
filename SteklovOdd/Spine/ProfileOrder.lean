import Spine.ProfileBounds

/-! Order properties of the variational profile, independent of concavity. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

theorem symArcs_nested {α β : ℝ} (hab : α ≤ β) (m : ℕ) :
    symArcs α m ⊆ symArcs β m := by
  rintro x ⟨hx, j, hj⟩
  exact ⟨hx, j, hj.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hab Real.pi_pos.le) (Nat.cast_nonneg m))⟩

theorem bdryL2_symArcs_mono (m : ℕ) (p : TrigPoly) :
    Monotone (fun α => bdryL2 (symArcs α m) p) := by
  intro α β hab
  let f (x : ℝ) := (trigEval p x) ^ 2
  have hc : Continuous f := (continuous_pow 2).comp (analyticOnNhd_trigEval p).continuous
  have hi₀ : IntegrableOn f (Set.Ico (0 : ℝ) (2 * Real.pi)) volume :=
    hc.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hi : IntegrableOn f (symArcs β m) volume := hi₀.mono_set (fun _ hx => hx.1)
  exact setIntegral_mono_set hi (Filter.Eventually.of_forall fun x => sq_nonneg _)
    (Filter.Eventually.of_forall fun _ h => symArcs_nested hab m h)

/-- Increasing the arc fraction preserves every positive denominator and
decreases the quotient of each admissible finite cosine polynomial. -/
theorem oddCosInf_antitone : AntitoneOn oddCosInf (Set.Ioo (0 : ℝ) 1) := by
  intro α ha β _ hab
  apply le_csInf (oddCosValues_nonempty ha)
  rintro q ⟨a, hp, rfl⟩
  have hm : bdryL2 (symArcs α 2) (baseMode 1 a) ≤ bdryL2 (symArcs β 2) (baseMode 1 a) :=
    bdryL2_symArcs_mono 2 (baseMode 1 a) hab
  exact (oddCosInf_le (hp.trans_le hm)).trans
    (div_le_div_of_nonneg_left (energy_nonneg _) hp hm)

theorem oddCosRecip_monotone : MonotoneOn oddCosRecip (Set.Icc (0 : ℝ) 1) := by
  intro α ha β hb hab
  rcases hab.lt_or_eq with h | rfl
  · rcases ha.1.lt_or_eq with h₀ | h₀
    · have ha' : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨h₀, h.trans_le hb.2⟩
      rcases hb.2.lt_or_eq with h₁ | h₁
      · have hb' : β ∈ Set.Ioo (0 : ℝ) 1 := ⟨h₀.trans h, h₁⟩
        rw [oddCosRecip_interior ha', oddCosRecip_interior hb']
        exact inv_anti₀ (zero_lt_one.trans_le (one_le_oddCosInf hb'))
          (oddCosInf_antitone ha' hb' hab)
      · rw [h₁, oddCosRecip_one]
        exact (oddCosRecip_bounds ha').2
    · rw [← h₀, oddCosRecip_zero]
      rcases hb.2.lt_or_eq with h₁ | h₁
      · exact (oddCosRecip_bounds ⟨ha.1.trans_lt h, h₁⟩).1.le
      · rw [h₁, oddCosRecip_one]
        exact zero_le_one
  · exact le_rfl

end SteklovOdd
