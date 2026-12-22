import RHRed.AHVRQuick.Spine.Abel
import RHRed.AHVRQuick.Spine.Arithmetic

/-!
The moving power in the single-test proposal. For n starting at zero the
actual cutoff is n+1. The input is an eventual bound on a finite test.
The Fourier integral and the analytic bound are outside this module.
-/

noncomputable section

namespace RHRed.AHVRQuick

open Real Finset Filter
open scoped Topology

def kernel (u : ℝ) : ℝ :=
  if u = 0 then 2 / 3 else 4 * (u - sin u) / u ^ 3

theorem kernel_pos {u : ℝ} (hu : 0 ≤ u) : 0 < kernel u := by
  rcases hu.eq_or_lt with h | h
  · subst u
    norm_num [kernel]
  rw [kernel, if_neg h.ne']
  exact div_pos (mul_pos (by norm_num) (sub_pos.mpr (Real.sin_lt h))) (pow_pos h _)

theorem kernel_lower {u : ℝ} (hu : 2 ≤ u) : 2 / u ^ 2 ≤ kernel u := by
  have hp : 0 < u := by linarith
  rw [kernel, if_neg hp.ne', div_le_div_iff₀ (pow_pos hp _) (pow_pos hp _)]
  have hs : 2 * u ≤ 4 * (u - sin u) := by linarith only [hu, Real.sin_le_one u]
  convert mul_le_mul_of_nonneg_right hs (sq_nonneg u) using 1 <;> ring

def movingWidth (n : ℕ) : ℝ := (√(log ((n : ℝ) + 1)))⁻¹

theorem movingWidth_zero : Tendsto movingWidth atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  exact tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp h))

def movingTest (b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range (n + 1), b i * ((i : ℝ) + 1) ^ (-movingWidth n)

/-- An eventual bound on the varying tests suffices, with no bound assumed
on the omitted finite prefix. The coefficients may have either sign. -/
theorem remove_width (b : ℕ → ℝ) {C η : ℝ} (hC : 0 ≤ C) (hη : 0 < η)
    (H : ∀ᶠ n in atTop, |movingTest b n| ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, |abelPrefix b n| ≤ K * ((n : ℝ) + 1) ^ η := by
  have ha : ∀ᶠ n in atTop, movingWidth n < η / 3 :=
    movingWidth_zero.eventually (gt_mem_nhds (by positivity : 0 < η / 3))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ha.and H)
  let B := ∑ i ∈ range N, |abelPrefix b i|
  have hB : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
  have hK := add_nonneg hC hB
  refine ⟨2 * (C + B), by positivity, ?_⟩
  refine powerTestBound b movingWidth η (C + B) N hK ?_ ?_ ?_
  · intro n hn
    have hb : |abelPrefix b n| ≤ B :=
      single_le_sum (f := fun i => |abelPrefix b i|) (fun _ _ => abs_nonneg _) (mem_range.mpr hn)
    have hv : 1 ≤ ((n : ℝ) + 1) ^ η := Real.one_le_rpow (by simp) hη.le
    exact hb.trans ((show B ≤ 2 * (C + B) by linarith only [hC, hB]).trans
      (le_mul_of_one_le_right (by positivity) hv))
  · intro n hn
    exact ⟨inv_nonneg.mpr (Real.sqrt_nonneg _), by linarith only [(hN n hn).1]⟩
  · intro n hn
    exact (hN n hn).2.trans (le_add_of_nonneg_right hB)

/-- For a primitive character the pole term is present just at level one. -/
def testCoeff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (i : ℕ) : ℝ :=
  ((twistTerm q χ (i + 1)).re - (if q = 1 then 1 else 0)) *
    ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * kernel (log ((i : ℝ) + 1))

theorem single_test {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {C η : ℝ}
    (hC : 0 ≤ C) (hη : 0 < η)
    (H : ∀ᶠ n in atTop, |movingTest (testCoeff χ) n| ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, |abelPrefix (testCoeff χ) n| ≤ K * ((n : ℝ) + 1) ^ η :=
  remove_width (testCoeff χ) hC hη H

end RHRed.AHVRQuick
