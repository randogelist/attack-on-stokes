import OZDI_asym.Density
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.NormNum

/-!
# From exceptional counts to natural and uniform density

The inputs are bounds on the actual counts. The finite-family theorem in
`OZDI_asym.Density` concerns a fixed set of tests. These lemmas also allow
the set of tests to vary with the shift or with the interval length.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

open Filter
open scoped Topology

/-- Every fixed positive exponent eventually bounds the count. -/
def Subpower (f : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ (n : ℝ) ^ ε

private theorem power_div_length {a : ℝ} (ha : a < 1) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ a / n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 - a))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp tendsto_natCast_atTop_atTop
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  exact (congrArg (fun t : ℝ => (n : ℝ) ^ t) (neg_sub 1 a)).trans
    (Real.rpow_sub_one hn'.ne' a)

/-- A sublinear power bound suffices for zero natural density. -/
theorem density_zero_of_power {f : ℕ → ℕ} {a : ℝ} (ha : a < 1)
    (h : ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ (n : ℝ) ^ a) :
    Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n =>
    div_nonneg (Nat.cast_nonneg (f n)) (Nat.cast_nonneg n)) ?_ (power_div_length ha)
  exact h.mono fun n hn => div_le_div_of_nonneg_right hn (Nat.cast_nonneg n)

theorem Subpower.density_zero {f : ℕ → ℕ} (h : Subpower f) :
    Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop (𝓝 0) :=
  density_zero_of_power (f := f) (a := 1 / 2) (by norm_num) (h (1 / 2) (by norm_num))

/-- The complementary count uses natural subtraction, including at n = 0. -/
theorem Subpower.density_one {f : ℕ → ℕ} (h : Subpower f) (hf : ∀ n, f n ≤ n) :
    Tendsto (fun n : ℕ => ((n - f n : ℕ) : ℝ) / n) atTop (𝓝 1) := by
  have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hz := hc.sub h.density_zero
  rw [sub_zero] at hz
  refine hz.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Nat.cast_sub (hf n), sub_div, div_self hn'.ne']

/-- The common cutoff is chosen before the window start. -/
theorem uniform_density_zero_of_power {f : ℕ → ℕ → ℕ} {a : ℝ} (ha : a < 1)
    (h : ∀ᶠ n : ℕ in atTop, ∀ u : ℕ, (f u n : ℝ) ≤ (n : ℝ) ^ a) :
    Tendsto (fun n : ℕ => ⨆ u : ℕ, (f u n : ℝ) / n) atTop (𝓝 0) := by
  have hb : ∀ᶠ n : ℕ in atTop, ∀ u : ℕ,
      (f u n : ℝ) / n ≤ (n : ℝ) ^ a / n :=
    h.mono fun n hn u => div_le_div_of_nonneg_right (hn u) (Nat.cast_nonneg n)
  refine squeeze_zero' ?_ (hb.mono fun _ hn => ciSup_le hn) (power_div_length ha)
  filter_upwards [hb] with n hn
  have hbd : BddAbove (Set.range fun u : ℕ => (f u n : ℝ) / n) := by
    refine ⟨(n : ℝ) ^ a / n, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact hn u
  refine le_trans ?_ (le_ciSup hbd 0)
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem uniform_density_zero {f : ℕ → ℕ → ℕ}
    (h : ∀ᶠ n : ℕ in atTop, ∀ u : ℕ, (f u n : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ)) :
    Tendsto (fun n : ℕ => ⨆ u : ℕ, (f u n : ℝ) / n) atTop (𝓝 0) :=
  uniform_density_zero_of_power (f := f) (a := 3 / 4) (by norm_num) h

end Secondgen.Admission.OZDIAsym.DensityOne

end
