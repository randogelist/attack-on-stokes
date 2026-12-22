import RHRed.AHVRQuick.Spine.Arithmetic
import RHRed.AHVRQuick.Spine.Band
import RHRed.LogThree
import New.Data.AdmissibleData

/-!
A separate path to A09. The upper estimate on a finite band of signed
character sums is an explicit hypothesis. The polar window provides
arbitrarily late small values with no assumption that the error converges.
-/

namespace RHRed.AHVRQuick

open Real Filter Parameters

theorem small_values (P : Parameters) (t : ℝ) (ht : 0 < t) (A : ℝ) :
    ∃ y ≥ A, primeError P.d P.N₀ y < t := by
  have polar := isPolar_primeError (d := P.d) (M := P.N₀) PrimeSevenModEight.mod_eight
    (P.coprime_N₁_d 0).coprime_mul_right
  obtain ⟨T, W⟩ := eventually_atTop.1 (RHRed.coarseWindow polar polar)
  let v := max T (max A (1 - log t))
  have hv : T ≤ v := le_max_left _ _
  have hvA : A ≤ v := (le_max_left _ _).trans (le_max_right _ _)
  have hvt : 1 - log t ≤ v := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨u, ⟨hu, _⟩, h⟩ := W v hv 0 ⟨le_rfl, (exp_pos v).le⟩
  simp only [zero_mul, sub_zero] at h
  refine ⟨exp u, ?_, h.trans_lt ?_⟩
  · linarith only [hvA, hu, add_one_le_exp u]
  · exact (Real.exp_lt_exp.mpr (by linarith only [hvt] : -v < log t)).trans_eq (exp_log ht)

/-- This condition uses only finite coefficients, logarithms and the two radii. -/
def BandBound (P : Parameters) (ε C : ℝ) : Prop :=
  ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, 2 * x ≤ y → y ≤ 4 * x →
    shell P.d P.N₀ ⌈y⌉₊ x y ≤ C * x ^ (4 * ε + (2 : ℝ)⁻¹ - 1)

theorem eventual_of_shell (P : Parameters) {ε C : ℝ}
    (h : 0 < ε / 6 ∧ ε < 1 / 100) (hC : 0 ≤ C) (H : BandBound P ε C) :
    ∀ᶠ x in atTop, primeError P.d P.N₀ x ≤ x ^ (8 * ε + 2⁻¹ - 1) := by
  apply eventually_of_band h hC (small_values P)
  unfold BandBound at H
  filter_upwards [H, eventually_gt_atTop (0 : ℝ)] with x hs hx
  intro y hlo hhi
  have hxy : x ≤ y := by linarith only [hx, hlo]
  have hy : y ≤ (⌈y⌉₊ : ℝ) := Nat.le_ceil y
  rw [← shell_eq P.d P.N₀ hx (hx.trans_le hxy) (hxy.trans hy) hy]
  exact hs y hlo hhi

end RHRed.AHVRQuick
