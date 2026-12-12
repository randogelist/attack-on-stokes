import OddZeta.Uniform10r3.Spine.RadialError
import OddZeta.Uniform10r3.Spine.RadialNode
import OddZeta.Uniform10r3.Spine.Gap

/-! The exact four coefficients on the Cauchy circles of the derivative sums. -/
noncomputable section
namespace UniformOddZeta.Fourier
open Real
variable {ι : Type*} [DecidableEq ι]

def reciprocal (R m : ℝ) (u : ℂ) : ℂ := ((R : ℂ) / ((m : ℂ) + u)) ^ 2

def quartic (x y : ℝ) : ℝ := poly (U1 x) (U2 x) (U3 x) (U4 x) y

theorem circle_bound (s : Finset ι) (m : ι → ℝ) (u : ι → ℂ) (R N x : ℝ)
    (hs : 1 ≤ s.card) (hR : 4 ≤ R)
    (hm : ∀ i ∈ s, R + 1 ≤ m i) (hu : ∀ i ∈ s, ‖u i‖ ≤ (R⁻¹)^3)
    (hne : ∀ i ∈ s, ∀ j ∈ s.erase i, reciprocal R (m i) (u i) ≠ reciprocal R (m j) (u j)) :
    logPairs s (fun i => reciprocal R (m i) (u i)) +
        N * (∑ i ∈ s, quartic x ((R / m i)^2)) ≤
      -(s.card:ℝ)^2 * log 4 + N^2 * T x + N * ((s.card:ℝ) - C x * N) * b0 x +
        ((s.card:ℝ) * log 4 + 10 * (s.card:ℝ)^2 / R + 2 * (s.card:ℝ) * log R) := by
  let θ (i : ι) := arccos (2 * (R / m i)^2 - 1)
  have hpos : 0 < R := by linarith
  have hr : 2 ≤ R := by linarith
  have ht (i : ι) (hi : i ∈ s) : (1 + cos (θ i)) / 2 = (R / m i)^2 := by
    have mp : 0 < m i := by linarith only [hm i hi, hpos]
    have hq : R / m i ≤ 1 := (div_le_iff₀ mp).mpr (by linarith only [hm i hi])
    have hn : 0 ≤ R / m i := by positivity
    have hv : (R / m i)^2 ≤ 1 := by nlinarith only [hq, hn]
    unfold θ
    rw [cos_arccos (by nlinarith only [sq_nonneg (R/m i)]) (by linarith only [hv])]
    ring
  have he (i : ι) (hi : i ∈ s) :
      ‖reciprocal R (m i) (u i) - (↑((1 + cos (θ i)) / 2 : ℝ) : ℂ)‖ ≤ 2 / R ^ 4 := by
    rw [ht i hi]
    exact (radial_node R (m i) (u i) hR (hm i hi) (hu i hi)).1
  have h := weighted_radial_bound s θ (fun i => reciprocal R (m i) (u i))
    (U1 x) (U2 x) (U3 x) (U4 x) (C x) N (1 - 1/R)
    (radius_pos R hr) (sub_lt_self _ (by positivity)) hne
    (fun i hi j hj => radial_pair_error R _ _ hR (he i hi) (he j (Finset.mem_erase.mp hj).2))
  have hh : (∑ i ∈ s, quartic x ((R / m i)^2)) =
      ∑ i ∈ s, poly (U1 x) (U2 x) (U3 x) (U4 x) ((1 + cos (θ i)) / 2) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ht i hi] <;> rfl
  rw [hh]
  exact h.trans (add_le_add le_rfl (radialError_le _ R (by exact_mod_cast hs) hr))

end UniformOddZeta.Fourier
