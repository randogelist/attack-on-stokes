import EmporerAllDimensions.HerglotzDynamics.Cross.Spine.BX34
import EmporerAllDimensions.HerglotzDynamics.Cross.Spine.BX35
import EmporerAllDimensions.HerglotzDynamics.Cross.Spine.BX37
import EmporerAllDimensions.HerglotzDynamics.Cross.Spine.BX38

/-! The three scalar measurements, on the same indexing and normalization. -/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.HerglotzDynamics.Cross
open Filter Topology
open scoped Classical

def sampleEnergy (a : ℕ → ℂ) (X : ℕ) : ℝ :=
  ∑ n ∈ Finset.range X, if n = 0 then 0 else
    ‖transform a (Complex.I * (dyad n : ℂ)) 0 1‖ ^ 2 / ((n : ℝ) * (n + 1))

theorem sampleEnergy_nonneg (a : ℕ → ℂ) (X : ℕ) : 0 ≤ sampleEnergy a X := by
  apply Finset.sum_nonneg
  intro n _
  split <;> positivity

theorem sampleEnergy_cut (a : ℕ → ℂ) {s : ℝ}
    (hs : Tendsto (logRatio (sampleEnergy a)) atTop (𝓝 s)) (r : ℝ) :
    logCut (sampleEnergy a) r ↔ s < r :=
  logCut_of_limit _ (fun X _ => sampleEnergy_nonneg a X) hs r

theorem rankWeight_total : HasSum rankWeight 1 := by
  have hh := (hasSum_geometric_of_lt_one (r := (1/2 : ℝ))
    (by norm_num) (by norm_num)).mul_right (1/2)
  norm_num at hh
  exact hh

theorem observed_moment (D : LocationData) (rank start : ℕ → ℕ)
    (u error : ℕ → ℝ) (f g : ℕ → Bool) (p : ℝ) (hp : 0 < p)
    (hf : HeatFrequencies rank start rankWeight)
    (hu : ∀ l, 0 ≤ u l ∧ u l ≤ 3)
    (herr : Tendsto (fun l => error l ^ p) atTop (𝓝 0))
    (hbound : ∀ᶠ l in atTop, heatMoving rank D.rows f g l ≤ u l ∧
      u l ≤ max (heatMoving rank D.rows f g l) (error l)) :
    Tendsto (heatMean start (fun l => u l ^ p)) atTop
      (𝓝 (∑' n, rankTerm D.flags p f g n)) := by
  exact heat_moment rank start rankWeight u error D.rows D.flags f g p hp
    (by intro n; unfold rankWeight; positivity) rankWeight_total hf D.stabilizes hu herr hbound

theorem LocationData.line_iff_mass (D : LocationData) : D.Line ↔ baseMass D.flags = 0 := by
  rw [baseMass_eq_zero_iff, badFlag_eq_zero_iff, D.flags_iff]

theorem LocationData.line_iff_profile (D : LocationData) (A : RankClasses) :
    D.Line ↔ finiteProfile A D.flags 1 = 0 := by
  rw [D.line_iff_mass, finiteProfile_eq A D.flags (by norm_num : (0 : ℝ) < 1)]
  simp

end EmporerAllDimensions.HerglotzDynamics.Cross
end
