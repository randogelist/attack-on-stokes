import TheEndOfRH.GL2ScaledFailuresR12.Spine.Band
import TheEndOfRH.GL2ScaledFailuresR12.Spine.Union

/-! The chart R = t^32 makes every grid exponent integral. This is the
conductor choice (283), separate from the chart for (269). -/

set_option autoImplicit false
noncomputable section
namespace R07GL2.Scaled.R12

open Filter
open scoped Classical

variable {M X : Type*} [Monoid X]

def gridScale : ℝ → ℝ := powerChart (3 / 3200000000)

def gridQ (t : ℝ) : ℝ := Real.exp (t ^ 32)

def gridJ (t : ℝ) : ℕ := ⌊t ^ 8⌋₊

def centers (t : ℝ) : Finset ℤ :=
  Finset.Icc (-(⌊t ^ 4⌋₊ : ℤ)) (⌊t ^ 4⌋₊ : ℤ)

def cell (D : Twists M X) (l : M) (x : X) (j : ℕ) (b : ℤ) : ℕ :=
  D.distinctHigh l (x ^ j) (5 * (b : ℝ))

def violations (D : Twists M X) (l : M) (t : ℝ) : Finset X :=
  (D.generators l (t ^ 32)).filter (fun x =>
    ∃ j ∈ Finset.Icc 1 (gridJ t), ∃ b ∈ centers t, (cell D l x j b : ℝ) ≤ t ^ 4)

/-- The single-entry estimate in the proof of (284), specialized to
r = t^4. The analytic input is uniform in the power and the height. -/
def Entry284 (D : Twists M X) (T : ℝ → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧ ∀ᶠ U : ℝ in atTop,
    Threat T c U → ∀ l, D.atMod ((gridScale U)^32) l →
      let t := gridScale U
      ∀ j ∈ Finset.Icc 1 (gridJ t), ∀ b ∈ centers t,
        (((D.generators l (t ^ 32)).filter
          (fun x => (cell D l x j b : ℝ) ≤ t ^ 4)).card : ℝ)
          ≤ (j : ℝ) * (C * gridQ t * Real.log t / t ^ 24)

def Test286 (D : Twists M X) : Prop :=
  ∀ᶠ t : ℝ in atTop, ∃ l, D.atMod (t^32) l ∧
    gridQ t / t^2 ≤ ((violations D l t).card : ℝ)

theorem centers_card {t : ℝ} (ht : 1 ≤ t) :
    ((centers t).card : ℝ) ≤ 3 * t^4 := by
  have hc : (centers t).card = 2 * ⌊t^4⌋₊ + 1 := by
    unfold centers
    rw [Int.card_Icc]
    omega
  rw [hc]
  push_cast
  have h4 : 1 ≤ t^4 := one_le_pow₀ ht
  have hf : (⌊t^4⌋₊ : ℝ) ≤ t^4 := Nat.floor_le (by positivity)
  linarith

theorem grid_bound {D : Twists M X} {l : M} {C t : ℝ}
    (hC : 0 < C) (ht : 1 < t)
    (hentry : ∀ j ∈ Finset.Icc 1 (gridJ t), ∀ b ∈ centers t,
      (((D.generators l (t ^ 32)).filter
        (fun x => (cell D l x j b : ℝ) ≤ t ^ 4)).card : ℝ)
        ≤ (j : ℝ) * (C * gridQ t * Real.log t / t ^ 24)) :
    ((violations D l t).card : ℝ) ≤ 3 * C * gridQ t * Real.log t / t^4 := by
  have hp : 0 < t := by linarith
  have hq : 0 < gridQ t := Real.exp_pos _
  have hlog := Real.log_pos ht
  have hj : (gridJ t : ℝ) ≤ t^8 := Nat.floor_le (by positivity)
  have hj2 : (gridJ t : ℝ)^2 ≤ (t^8)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hj 2
  have hb : 0 ≤ C * gridQ t * Real.log t / t ^ 24 := by positivity
  have hu := zeroGrid_union_bound (D.generators l (t ^ 32)) (gridJ t)
    (centers t) (cell D l) (t^4) (C * gridQ t * Real.log t / t^24) hb hentry
  -- Compare membership without identifying the two decision procedures.
  refine le_trans ?_ (hu.trans ?_)
  · apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro x hx
    simpa only [violations, Finset.mem_filter] using hx
  calc
    _ ≤ 3 * t^4 * (t^8)^2 * (C * gridQ t * Real.log t / t^24) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (centers_card ht.le) hj2 (sq_nonneg _) (by positivity)) hb
    _ = _ := by field_simp <;> ring

theorem grid_gap {C t : ℝ} (hC : 0 < C) (ht : 1 < t) (hlarge : 3*C < t) :
    3 * C * gridQ t * Real.log t / t^4 < gridQ t / t^2 := by
  have hp : 0 < t := by linarith
  have hq : 0 < gridQ t := Real.exp_pos _
  have hlog : Real.log t < t := by linarith only [Real.log_le_sub_one_of_pos hp]
  have hsmall : 3 * C * Real.log t < t^2 := by
    rw [sq]
    exact (mul_lt_mul_of_pos_left hlog (by positivity : 0 < 3*C)).trans
      (mul_lt_mul_of_pos_right hlarge hp)
  calc
    _ = gridQ t * (3 * C * Real.log t) / t^4 := by ring
    _ < gridQ t * t^2 / t^4 :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hsmall hq) (by positivity)
    _ = _ := by field_simp

theorem band_of_grid {D : Twists M X} {T : ℝ → ℝ}
    (hu : Entry284 D T) (ht : Test286 D) : Band77 T := by
  unfold Test286 at ht
  apply band_of_no_threat
  intro c hc
  obtain ⟨C, hC, hbound⟩ := hu c hc
  have hlim : Tendsto gridScale atTop atTop :=
    powerChart_limit (rate := 3 / 3200000000) (by norm_num)
  filter_upwards [hbound, hlim.eventually ht,
    hlim.eventually (eventually_gt_atTop (1 : ℝ)),
    hlim.eventually (eventually_gt_atTop (3*C))] with U hU htest hs hlarge
  intro hth
  obtain ⟨l, hl, hle⟩ := htest
  exact (not_le_of_gt (grid_gap hC hs hlarge))
    (hle.trans (grid_bound (D := D) (l := l) hC hs (hU hth l hl)))

end R07GL2.Scaled.R12
end
