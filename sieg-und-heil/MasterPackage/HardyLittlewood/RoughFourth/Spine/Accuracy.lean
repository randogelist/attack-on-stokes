import MasterPackage.HardyLittlewood.RoughFourth.Spine.Projection

/-!
# An inverse-square upper test without a uniform benchmark bound

The normalization is log⁴ X / X². The finite threshold uses the observed
retained total. The proof never bounds a or b uniformly in j.
-/
set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology
namespace MasterPackage.HardyLittlewood.RoughFourth

variable {h : ℕ} {S : ℝ}

theorem ProjectedInputs.control (H : ProjectedInputs h S) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
      |contrast h j X (share S j X) - (countMean h X - S)| ≤ C / (j:ℝ) ∧
      0 ≤ collisionMass h j X (share S j X) (1-share S j X) ∧
      collisionMass h j X (share S j X) (1-share S j X) ≤ (C / (j:ℝ))^2 := by
  obtain ⟨C, hc, hr⟩ := H
  refine ⟨2*C, by positivity, ?_⟩
  filter_upwards [hr, eventually_ge_atTop (1 : ℕ)] with j rows hj
  have hj₀ : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  have he : 0 < (2*C / (j:ℝ))^2 := by positivity
  filter_upwards [rows, eventually_ge_atTop (4 : ℕ), eventually_ge_atTop h,
    collision_small h j hj he] with X r hX hh hl
  have hp := share_range S j X
  refine ⟨?_, hl _ _ hp.1 (sub_pos.mpr hp.2)⟩
  rw [mul_div_assoc]
  exact projection_error hj hX hh hp r.1 r.2

private theorem abs_from_square {x d : ℝ} (hd : 0 ≤ d) (hx : x^2 ≤ d^2) :
    |x| ≤ d := by
  by_contra! h
  have hp := mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg (hd.trans_lt h) hd)
  rw [show (|x|-d) * (|x|+d) = |x|^2 - d^2 by ring, sq_abs] at hp
  linarith

theorem ProjectedInputs.upper_iff_count (H : ProjectedInputs h S) :
    AdjustedUpper h S ↔ Tendsto (countMean h) atTop (𝓝 S) := by
  obtain ⟨C, hc, he⟩ := H.control
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  constructor
  · rintro ⟨D, hd, hu⟩
    apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt ((D + 2*C) / ε)
    obtain ⟨j, hj, hjX⟩ := hu (N+K+1)
    have hj₀ : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
    have hscale : (D + 2*C) / ε < (j:ℝ) :=
      hK.trans_le (by exact_mod_cast (show K ≤ j by omega))
    have ht : D/(j:ℝ) + 2*(C/(j:ℝ)) < ε := by
      rw [← mul_div_assoc, ← add_div, div_lt_iff₀ hj₀]
      linarith only [(div_lt_iff₀ hε).mp hscale]
    filter_upwards [hN j (by omega), hjX] with X hr hx
    obtain ⟨ha, _, hl⟩ := hr
    have hs : (contrast h j X (share S j X))^2 ≤ (D/(j:ℝ) + C/(j:ℝ))^2 := by
      rw [← adjusted_identity]
      have hcross : 0 ≤ (D / (j:ℝ)) * (C / (j:ℝ)) := by positivity
      linarith only [hx, hl, hcross]
    have hb := abs_from_square (by positivity) hs
    rw [Real.dist_eq, abs_lt]
    obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
    obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
    constructor <;> linarith only [ht, ha₁, ha₂, hb₁, hb₂]
  · intro hm
    refine ⟨2*C, by positivity, ?_⟩
    intro J
    let j := J+N+1
    have hj : N ≤ j := by unfold j; omega
    have hj₀ : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by unfold j; omega)
    have hs : 0 < C / (j:ℝ) := div_pos hc hj₀
    refine ⟨j, by unfold j; omega, ?_⟩
    filter_upwards [hN j hj, Metric.tendsto_nhds.1 hm _ hs] with X hr hx
    rw [Real.dist_eq] at hx
    obtain ⟨ha, hl, _⟩ := hr
    have hbound : |contrast h j X (share S j X)| ≤ 2*C/(j:ℝ) := by
      rw [mul_div_assoc, abs_le]
      obtain ⟨h₁, h₂⟩ := abs_le.mp ha
      obtain ⟨h₃, h₄⟩ := abs_lt.mp hx
      constructor <;> linarith only [h₁, h₂, h₃, h₄]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hbound 2
    rw [sq_abs, ← adjusted_identity] at hsq
    exact (le_add_of_nonneg_right hl).trans hsq

end MasterPackage.HardyLittlewood.RoughFourth
