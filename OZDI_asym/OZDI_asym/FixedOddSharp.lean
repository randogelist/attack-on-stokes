import OZDI_asym.FixedOddSharp.Margin
import OZDI_asym.FixedOddSharp.Optimal
import OZDI_asym.FixedOddSharp.Signs
import OZDI_asym.FixedOddSharp.Witness

/-!
# Sharp linear height coefficient for two derivatives at three

The bound n/2 − 1 holds at every order n ≥ 20. At each odd order
n = 2m+1 ≥ 21, the test Y + (m+1)X fails the same absolute margin.
The set of eventually valid slopes therefore has least upper bound 1/2.
No membership claim is made at the boundary.
-/

noncomputable section

open Filter
open scoped Topology

namespace Secondgen.Admission.FixedOdd

/-- An explicit degree-one obstruction at every sufficiently large odd order. -/
theorem odd_obstruction (m : ℕ) (hm : 20 ≤ 2 * m + 1) :
    ¬ ClearsAt (2 * m + 1) ((((2 * m + 1 : ℕ) : ℝ) + 1) / 2) := by
  intro hc
  obtain ⟨hdeg, hbox⟩ := witness_bounds m
  have hcap := cap_two (2 * m + 1) hm
  have h := hc (witness m) (by omega) (by omega) hbox
  rw [witness_eval] at h
  exact (not_lt_of_ge (cancellation_norm _ hm).le) h

/-- The window (u,u+L] counts each failing order once. -/
def sharpFailures (u L : ℕ) : ℕ := by
  classical
  exact ((Finset.range L).filter (fun j =>
    ¬ ClearsAt (u + j + 1) ((((u + j + 1 : ℕ) : ℝ) / 2) - 1))).card

theorem sharp_window_bound (u L : ℕ) : sharpFailures u L ≤ 19 := by
  classical
  unfold sharpFailures
  rw [← Finset.card_range 19]
  apply Finset.card_le_card
  intro j hj
  apply Finset.mem_range.mpr
  by_contra! hge
  exact (Finset.mem_filter.mp hj).2 (sharp_margin (u + j + 1) (by omega))

theorem sharp_uniform_density :
    Tendsto (fun L : ℕ => ⨆ u : ℕ, (sharpFailures u L : ℝ) / L) atTop (𝓝 0) := by
  have bound (L u : ℕ) : (sharpFailures u L : ℝ) / L ≤ ((19 : ℕ) : ℝ) / L :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (sharp_window_bound u L)) (Nat.cast_nonneg L)
  refine squeeze_zero ?_ (fun L => ciSup_le (bound L))
    (tendsto_const_div_atTop_nhds_zero_nat ((19 : ℕ) : ℝ))
  intro L
  have hb : BddAbove (Set.range fun u : ℕ => (sharpFailures u L : ℝ) / L) := by
    refine ⟨((19 : ℕ) : ℝ) / L, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact bound L u
  refine le_trans ?_ (le_ciSup hb 0)
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

end Secondgen.Admission.FixedOdd

namespace Secondgen.Admission

open FixedOdd

/-- Formula (1e), uniform failure density and optimality of the asymptotic
linear coefficient for the same absolute margin and degree cap. -/
theorem OZDI_FIXED_ODD_DERIVATIVE_DENSITY_SHARP :
    (∀ n ≥ 20, ClearsAt n ((n : ℝ) / 2 - 1)) ∧
    (∀ u L : ℕ, sharpFailures u L ≤ 19) ∧
    Tendsto (fun L : ℕ => ⨆ u : ℕ, (sharpFailures u L : ℝ) / L) atTop (𝓝 0) ∧
    (∀ m : ℕ, 20 ≤ 2 * m + 1 →
      ¬ ClearsAt (2 * m + 1) ((((2 * m + 1 : ℕ) : ℝ) + 1) / 2)) ∧
    (∀ a : ℝ, a < 1 / 2 → a ∈ linearHeights ClearsAt) ∧
    (∀ a : ℝ, 1 / 2 < a → ∀ N : ℕ, ∃ n ≥ N, Odd n ∧ ¬ ClearsAt n (a * (n : ℝ))) ∧
    IsLUB (linearHeights ClearsAt) (1 / 2 : ℝ) :=
  ⟨sharp_margin, sharp_window_bound, sharp_uniform_density, odd_obstruction,
    optimal_height ClearsAt clearsAt_antitone sharp_margin odd_obstruction⟩

end Secondgen.Admission

end
