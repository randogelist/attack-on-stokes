import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHSplitPNT.Spine.FieldRow
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHSplitPNT.Spine.Mellin

/-!
# The one-sided splitting PNT at a single field

Arithmetic heights in the sharp estimate are real. The Euler row is
sampled at the natural cutoffs. Small cutoffs are absorbed using only
the nonnegativity of the split-prime count.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.SplitPNT

open Filter WX06 Infrastructure

variable (K : Type) [Field K] [NumberField K]

def SharpAt (a : ℝ) : Prop :=
  ∃ C X : ℝ, 0 ≤ C ∧ 2 ≤ X ∧ ∀ x : ℝ, X ≤ x →
    x - C * x ^ a ≤ theta (Module.finrank ℚ K) (splits K) x

def FourthAt (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop,
    ((m^4 : ℕ) : ℝ) / 2 - C * ((m^4 : ℕ) : ℝ)^a ≤ riesz (fieldWeight K) (m^4)

private theorem theta_nonneg (x : ℝ) :
    0 ≤ theta (Module.finrank ℚ K) (splits K) x := by
  unfold theta
  refine Finset.sum_nonneg ?_
  intro n _
  by_cases h : n.Prime ∧ splits K n
  · rw [weight, if_pos h]
    have hn : 1 ≤ n := h.1.one_lt.le
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hn))
  · simp [weight, h]

/-- Each cell [k,k+1] has midpoint k+1/2. Summing these midpoints
avoids a separate asymptotic argument for the discrete main term. -/
private theorem midpoint_sum (N : ℕ) :
    (∑ k ∈ Finset.range N, ((k : ℝ) + 1/2)) = (N : ℝ) / 2 * N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

/-- Sharp one-sided counts imply a Riesz bound at every positive integer,
with a field-dependent adjustment for the initial interval. -/
theorem sharp_riesz {a : ℝ} (ha : 0 < a) (h : SharpAt K a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N : ℕ, 0 < N →
      (N : ℝ) / 2 - B * (N : ℝ)^a ≤ riesz (fieldWeight K) N := by
  obtain ⟨C, X, hC, hX, h⟩ := h
  have hD : 0 ≤ C + X := by linarith
  refine ⟨C + X + 1, by linarith, ?_⟩
  intro N hN
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from hN)
  have hp := Real.one_le_rpow h1 ha.le
  have ht : ∀ k ∈ Finset.range N,
      ((k : ℝ) + 1/2) - (C + X + 1) * (N : ℝ)^a ≤
        ∑ n ∈ Finset.range (k+1), fieldWeight K n := by
    intro k hk
    have hle : (k : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.mp hk).le
    have htheta : (k : ℝ) - (C + X) * (N : ℝ)^a ≤
        theta (Module.finrank ℚ K) (splits K) (k : ℝ) := by
      by_cases hlarge : X ≤ (k : ℝ)
      · have hc := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg k) hle ha.le) hC
        have hx := mul_nonneg (show 0 ≤ X by linarith) (Real.rpow_nonneg hn.le a)
        linarith only [h _ hlarge, hc, hx]
      · have hcost := mul_le_mul_of_nonneg_left hp hD
        linarith only [hcost, theta_nonneg K k, hC, lt_of_not_ge hlarge]
    rw [theta, Nat.floor_natCast] at htheta
    unfold fieldWeight
    linarith only [htheta, hp]
  have hsum := Finset.sum_le_sum ht
  rw [Finset.sum_sub_distrib, midpoint_sum, Finset.sum_const, nsmul_eq_mul,
    Finset.card_range] at hsum
  change _ ≤ ∑ n ∈ Finset.range N, (1 - (n : ℝ) / (N : ℝ)) * fieldWeight K n
  rw [← prefix_eq_riesz, le_div_iff₀ hn]
  linarith only [hsum]

theorem sharp_fourth {a : ℝ} (ha : 0 < a) (h : SharpAt K a) : FourthAt K a := by
  obtain ⟨B, hB, hall⟩ := sharp_riesz K ha h
  refine ⟨B, hB, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  exact hall (m^4) (by positivity)

theorem sharp_mean {a : ℝ} (ha : 0 < a) (h : SharpAt K a) :
    MeanLower (fieldError K) a := by
  obtain ⟨B, hB, hall⟩ := sharp_riesz K ha h
  refine ⟨B, hB, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  refine le_trans ?_ (riesz_bound K N)
  linarith only [hall N hN]

/-- Apply the variable-boundary argument to the project's actual Dedekind row. -/
theorem level_nonzero (D : FieldCompletion K) {a : ℝ}
    (ha : 1/2 ≤ a) (ha1 : a < 1) (low : MeanLower (fieldError K) a)
    {s : ℂ} (hs : a < s.re) : D.value s ≠ 0 :=
  polar_nonzero D.polar ha ha1 low hs

end Secondgen.Admission.OddURH.SplitPNT

end
