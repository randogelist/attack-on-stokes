import TheEndOfRH.GL2ScaledFailuresR12.Spine.Grid

/-! The logarithmic estimate for one power and one height in §91.
The reduction uses the chart R = t^32 and the zero threshold r = t^4. -/

set_option autoImplicit false
noncomputable section
namespace R07GL2.Scaled.R12

open Filter
open scoped Classical

variable {M X : Type*} [Monoid X]

/-- The single-entry input before simplifying the two logarithms in (284). -/
def Raw284 (D : Twists M X) (T : ℝ → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧ ∀ᶠ U : ℝ in atTop,
    Threat T c U → ∀ l, D.atMod ((gridScale U)^32) l →
      let t := gridScale U
      let R := t^32
      let r := t^4
      ∀ j ∈ Finset.Icc 1 (gridJ t), ∀ b ∈ centers t,
        (((D.generators l R).filter
          (fun x => (cell D l x j b : ℝ) ≤ r)).card : ℝ)
          ≤ C * (j : ℝ) * (gridQ t / R) *
            (Real.log U + r^2 * Real.log (2 + R / r^2))

theorem grid_log_U (U : ℝ) :
    Real.log U = (3200000000 / 3 : ℝ) * Real.log (gridScale U) := by
  unfold gridScale powerChart logChart
  rw [Real.log_exp]
  ring

theorem grid_log_ratio {t : ℝ} (ht : 3 ≤ t) :
    Real.log (2 + t^32 / t^8) ≤ 25 * Real.log t := by
  have hp : 0 < t := by linarith
  have h24 : 1 ≤ t^24 := one_le_pow₀ (by linarith : 1 ≤ t)
  have hratio : t^32 / t^8 = t^24 := by
    field_simp <;> ring
  rw [hratio]
  have harg : 2 + t^24 ≤ t^25 := by
    calc
      2 + t^24 ≤ 3 * t^24 := by linarith only [h24]
      _ ≤ t * t^24 := mul_le_mul_of_nonneg_right ht (by positivity)
      _ = t^25 := by ring
  calc
    _ ≤ Real.log (t^25) := Real.log_le_log (by positivity) harg
    _ = 25 * Real.log t := by rw [Real.log_pow] <;> norm_num

/-- This constant is independent of the scale, the modulus and the grid. -/
def gridRawFactor : ℝ := 3200000000 / 3 + 25

theorem grid_log_weight {U : ℝ} (ht : 3 ≤ gridScale U) :
    let t := gridScale U
    Real.log U + (t^4)^2 * Real.log (2 + t^32 / (t^4)^2) ≤
      gridRawFactor * t^8 * Real.log t := by
  let t := gridScale U
  have h3 : 3 ≤ t := ht
  have h1 : 1 ≤ t := by linarith
  have h8 : 1 ≤ t^8 := one_le_pow₀ h1
  have hlog : 0 ≤ Real.log t := Real.log_nonneg h1
  have hleft : Real.log t ≤ t^8 * Real.log t := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h8 hlog
  have hright := mul_le_mul_of_nonneg_left (grid_log_ratio h3)
    (show 0 ≤ t^8 by positivity)
  have hu : Real.log U = (3200000000 / 3 : ℝ) * Real.log t := grid_log_U U
  change Real.log U + (t^4)^2 * Real.log (2 + t^32 / (t^4)^2) ≤
    gridRawFactor * t^8 * Real.log t
  rw [show (t^4)^2 = t^8 by ring, hu]
  calc
    _ ≤ (3200000000 / 3 : ℝ) * (t^8 * Real.log t) +
        t^8 * (25 * Real.log t) :=
      add_le_add (mul_le_mul_of_nonneg_left hleft (by norm_num)) hright
    _ = _ := by
      unfold gridRawFactor
      ring

theorem grid_entry_reduction {U C : ℝ} (j : ℕ) (hC : 0 < C)
    (ht : 3 ≤ gridScale U) :
    let t := gridScale U
    C * (j : ℝ) * (gridQ t / t^32) *
      (Real.log U + (t^4)^2 * Real.log (2 + t^32 / (t^4)^2)) ≤
    (j : ℝ) * ((C * gridRawFactor) * gridQ t * Real.log t / t^24) := by
  let t := gridScale U
  have h3 : 3 ≤ t := ht
  have hp : 0 < t := by linarith
  have hq : 0 < gridQ t := Real.exp_pos _
  calc
    C * (j : ℝ) * (gridQ t / t^32) *
        (Real.log U + (t^4)^2 * Real.log (2 + t^32 / (t^4)^2))
        ≤ C * (j : ℝ) * (gridQ t / t^32) *
          (gridRawFactor * t^8 * Real.log t) :=
      mul_le_mul_of_nonneg_left (grid_log_weight ht) (by positivity)
    _ = (j : ℝ) * ((C * gridRawFactor) * gridQ t * Real.log t / t^24) := by
      field_simp <;> ring

theorem entry_of_raw {D : Twists M X} {T : ℝ → ℝ}
    (h : Raw284 D T) : Entry284 D T := by
  intro c hc
  obtain ⟨C, hC, hbound⟩ := h c hc
  have hf : 0 < gridRawFactor := by norm_num [gridRawFactor]
  refine ⟨C * gridRawFactor, mul_pos hC hf, ?_⟩
  have hlim : Tendsto gridScale atTop atTop :=
    powerChart_limit (rate := 3 / 3200000000) (by norm_num)
  filter_upwards [hbound, hlim.eventually (eventually_ge_atTop (3 : ℝ))]
    with U hU ht
  intro hth l hl
  exact fun j hj b hb =>
    (hU hth l hl j hj b hb).trans (grid_entry_reduction j hC ht)

end R07GL2.Scaled.R12
end
