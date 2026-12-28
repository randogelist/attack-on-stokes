import AlgebraicNormality.Spine.Ridge

/-! On-orbit complex corrections. The rows use multipliers 1 through b^k. -/
noncomputable section
namespace AlgebraicNormality.Analytic
open Finset Filter Topology
set_option autoImplicit false

def phase (b : ℕ) (x : ℝ) (k : ℕ) (i h : Fin (b^k)) : ℂ :=
  Complex.exp (((2 * Real.pi * ((h.val : ℝ) + 1) * (b : ℝ)^i.val * x : ℝ) : ℂ) * Complex.I)

theorem phase_unit (b : ℕ) (x : ℝ) (k : ℕ) (i h : Fin (b^k)) :
    ‖phase b x k i h‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- Total variation cost of the atomic correction, before merging equal atoms. -/
def correctionCost {H : ℕ} (u : Fin H → ℂ) : ℝ :=
  (∑ i, ‖u i‖) / (H : ℝ)

def corrected {H : ℕ} (P : Fin H → Fin H → ℂ) (u : Fin H → ℂ) : Fin H → ℂ :=
  coeff P (fun i => 1 - u i)

theorem cost_sq_le {H : ℕ} (hH : 0 < H) (u : Fin H → ℂ) :
    correctionCost u ^ 2 ≤ coefficientEnergy u / (H : ℝ) := by
  have hp : (0 : ℝ) < H := by exact_mod_cast hH
  have hs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin H))
    (fun _ => (1 : ℝ)) (fun i => ‖u i‖)
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hs
  unfold correctionCost coefficientEnergy
  rw [div_pow, div_le_div_iff₀ (by positivity) hp]
  calc
    _ ≤ ((H : ℝ) * ∑ i, ‖u i‖ ^ 2) * H := mul_le_mul_of_nonneg_right hs hp.le
    _ = _ := by ring

/-- Equation (108) in normal-equation coordinates. The vector is required
to solve the full system, so its entries cannot be chosen freely. -/
def RidgeCondition (b : ℕ) (x : ℝ) (E : ℕ) : Prop :=
  ∃ a : ∀ k : ℕ, Fin (b^k) → ℂ,
    (∀ᶠ k in atTop, Stationary (phase b x k) ((k : ℝ)^E) (a k)) ∧
    Tendsto (fun k => ridgeLoss (phase b x k) (a k)) atTop (𝓝 0)

theorem ridgeCondition_iff (b : ℕ) (x : ℝ) (E : ℕ) :
    RidgeCondition b x E ↔
      Tendsto (fun k : ℕ => quadraticValue (phase b x k) ((k : ℝ)^E)) atTop (𝓝 0) := by
  constructor
  · rintro ⟨a,hs,hl⟩
    refine hl.congr' ?_
    filter_upwards [hs, eventually_gt_atTop (0 : ℕ)] with k hsk hk
    have hp : (0 : ℝ) < (k : ℝ)^E := by positivity
    unfold quadraticValue
    rw [stationary_unique _ hp hsk (ridgeVector_stationary _ hp)]
  · intro hl
    refine ⟨fun k => ridgeVector (phase b x k) ((k : ℝ)^E), ?_, hl⟩
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    exact ridgeVector_stationary _ (by positivity)

/-- Sufficient form of (113) with the correction supported on the orbit. -/
def OrbitCorrection (b : ℕ) (x : ℝ) (E : ℕ) : Prop :=
  ∃ u : ∀ k : ℕ, Fin (b^k) → ℂ,
    Tendsto (fun k => correctionCost (u k)) atTop (𝓝 0) ∧
    ∀ᶠ k in atTop, coefficientEnergy (corrected (phase b x k) (u k)) ≤ (k : ℝ)^E

theorem stationary_bounds {H : ℕ} (hH : 0 < H) (P : Fin H → Fin H → ℂ)
    {L : ℝ} (hL : 0 < L) (a : Fin H → ℂ) (hs : Stationary P L a) :
    correctionCost (fit P a) ^ 2 ≤ ridgeLoss P a ∧
    coefficientEnergy (corrected P (fit P a)) ≤ ridgeLoss P a * L := by
  have he := ridge_identity P hL a hs
  change ridgeLoss P a =
    coefficientEnergy (fit P a) / (H : ℝ) + coefficientEnergy (corrected P (fit P a)) / L at he
  have hp (v : Fin H → ℂ) : 0 ≤ coefficientEnergy v :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · rw [he]
    exact (cost_sq_le hH _).trans (le_add_of_nonneg_right (div_nonneg (hp _) hL.le))
  · apply (div_le_iff₀ hL).mp
    rw [he]
    exact le_add_of_nonneg_left (div_nonneg (hp _) (Nat.cast_nonneg _))

/-- The ridge minimizer itself supplies the correction. No change of exponent. -/
theorem correction_of_ridge {b E : ℕ} {x : ℝ} (hb : 2 ≤ b)
    (h : RidgeCondition b x E) : OrbitCorrection b x E := by
  obtain ⟨a,hs,hl⟩ := h
  let u := fun k => fit (phase b x k) (a k)
  have he : ∀ᶠ k in atTop,
      correctionCost (u k) ^ 2 ≤ ridgeLoss (phase b x k) (a k) ∧
      coefficientEnergy (corrected (phase b x k) (u k)) ≤
        ridgeLoss (phase b x k) (a k) * (k : ℝ)^E := by
    filter_upwards [hs, eventually_gt_atTop (0 : ℕ)] with k hsk hk
    have hb' : 0 < b := by omega
    exact stationary_bounds (pow_pos hb' k) _ (by positivity : 0 < (k : ℝ)^E) _ hsk
  refine ⟨u, ?_, ?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [he, hl.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with k hk hsmall
    rw [Real.dist_eq, sub_zero]
    have hlt : correctionCost (u k) ^ 2 < ε ^ 2 := hk.1.trans_lt hsmall
    by_contra! hge
    exact hlt.not_ge (by simpa only [sq_abs] using pow_le_pow_left₀ hε.le hge 2)
  · filter_upwards [he, hl.eventually (gt_mem_nhds zero_lt_one)] with k hk hsmall
    exact hk.2.trans (mul_le_of_le_one_left (by positivity) (le_of_lt hsmall))

/-- The same correction works at every positive threshold in the short interval. -/
theorem all_thresholds_of_ridge {b E : ℕ} {x : ℝ} (hb : 2 ≤ b)
    (h : RidgeCondition b x E) :
    ∃ u : ∀ k : ℕ, Fin (b^k) → ℂ,
      Tendsto (fun k => correctionCost (u k)) atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, ∀ η : ℝ, 0 < η →
        η^2 * (coefficientCount (corrected (phase b x k) (u k)) η : ℝ) ≤ (k : ℝ)^E := by
  obtain ⟨u,hu,hen⟩ := correction_of_ridge hb h
  refine ⟨u,hu,?_⟩
  filter_upwards [hen] with k hk
  intro η hη
  exact (coefficient_count_markov _ hη.le).trans hk

/-- Returning to the original exponential sums costs at most the mean variation. -/
theorem norm_correction {H : ℕ} (P : Fin H → Fin H → ℂ)
    (hu : ∀ i h, ‖P i h‖ = 1) (u : Fin H → ℂ) (h : Fin H) :
    ‖coeff P (fun _ => 1) h - corrected P u h‖ ≤ correctionCost u := by
  have he : coeff P (fun _ => 1) h - corrected P u h = coeff P u h := by
    unfold corrected coeff
    rw [← sub_div, ← Finset.sum_sub_distrib]
    apply congrArg (fun z : ℂ => z / (H : ℂ))
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [he]
  unfold correctionCost coeff
  rw [norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro i _
  rw [norm_mul, hu, one_mul]

/-- BX14 on the grid, directly from the quadratic criterion, at the same E.
The threshold can be arbitrary but must be fixed before taking the limit. -/
theorem original_count_of_ridge {b E : ℕ} {x : ℝ} (hb : 2 ≤ b)
    (h : RidgeCondition b x E) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, η^2 *
      (coefficientCount (coeff (phase b x k) (fun _ => 1)) η : ℝ) ≤ 4 * (k : ℝ)^E := by
  obtain ⟨u,hu,hc⟩ := all_thresholds_of_ridge hb h
  filter_upwards [hu.eventually (gt_mem_nhds (half_pos hη)), hc] with k hk hgrid
  have hsub : coefficientCount (coeff (phase b x k) (fun _ => 1)) η ≤
      coefficientCount (corrected (phase b x k) (u k)) (η/2) := by
    apply card_le_card
    intro j hj
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have ha := (mem_filter.mp hj).2
    have hdiff := (norm_sub_norm_le (coeff (phase b x k) (fun _ => 1) j)
        (corrected (phase b x k) (u k) j)).trans
      (norm_correction _ (phase_unit b x k) (u k) j)
    have hcost : correctionCost (u k) < η / 2 := hk
    linarith
  have hmono := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hsub) (sq_nonneg η)
  refine hmono.trans ?_
  linarith only [hgrid (η/2) (half_pos hη)]

/-- Single quadratic limit (108) implies the original count at the grid horizon.
The multiplier index h : Fin (b^k) represents h.val + 1 in the phase. -/
theorem short_multipliers_of_quadratic_limit {b E : ℕ} {x : ℝ} (hb : 2 ≤ b)
    (h : Tendsto (fun k : ℕ => quadraticValue (phase b x k) ((k : ℝ)^E)) atTop (𝓝 0)) :
    ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop,
      η^2 * (coefficientCount (coeff (phase b x k) (fun _ => 1)) η : ℝ) ≤
      4 * (k : ℝ)^E :=
  fun _ hη => original_count_of_ridge hb ((ridgeCondition_iff b x E).mpr h) hη

end AlgebraicNormality.Analytic
end
