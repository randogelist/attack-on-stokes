import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

/-! The symmetric Gamma factor with the tangent denominator cleared.
The identity holds on a full neighborhood, including the origin. -/

open Filter
open scoped Topology

namespace OZDI.FixedPair

theorem gamma_pair : ∀ᶠ z : ℂ in 𝓝 (0 : ℂ),
    let t := z / 2 * (Real.pi : ℂ)
    Complex.Gamma (1 - z) * Complex.Gamma (1 + z) * (Complex.sin t)^2 *
      Complex.cos t = t * Complex.sin t := by
  have hc : Continuous (fun z : ℂ => Complex.cos (z / 2 * (Real.pi : ℂ))) := by
    fun_prop
  have ht : Tendsto (fun z : ℂ => Complex.cos (z / 2 * (Real.pi : ℂ)))
      (𝓝 (0 : ℂ)) (𝓝 (1 : ℂ)) := by
    simpa only [zero_div, zero_mul, Complex.cos_zero] using hc.tendsto 0
  filter_upwards [ht.eventually (eventually_ne_nhds (one_ne_zero : (1 : ℂ) ≠ 0))]
    with z hcos
  let t := z / 2 * (Real.pi : ℂ)
  change Complex.cos t ≠ 0 at hcos
  change Complex.Gamma (1 - z) * Complex.Gamma (1 + z) * (Complex.sin t)^2 *
    Complex.cos t = t * Complex.sin t
  by_cases hs : Complex.sin t = 0
  · simp [hs]
  have hz : z ≠ 0 := by
    intro he
    exact hs (by simp [t, he])
  have hd : Complex.sin ((Real.pi : ℂ) * z) = 2 * Complex.sin t * Complex.cos t := by
    rw [show (Real.pi : ℂ) * z = 2 * t by dsimp only [t]; ring, Complex.sin_two_mul]
  have hn : Complex.sin ((Real.pi : ℂ) * z) ≠ 0 := by
    rw [hd]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hs) hcos
  have href : Complex.Gamma z * Complex.Gamma (1 - z) *
      Complex.sin ((Real.pi : ℂ) * z) = (Real.pi : ℂ) := by
    rw [Complex.Gamma_mul_Gamma_one_sub, div_mul_cancel₀ _ hn]
  calc
    _ = z / 2 * Complex.sin t * (Complex.Gamma z * Complex.Gamma (1 - z) *
        (2 * Complex.sin t * Complex.cos t)) := by
      rw [add_comm (1 : ℂ) z, Complex.Gamma_add_one z hz]
      ring
    _ = t * Complex.sin t := by
      rw [← hd, href]
      dsimp only [t]
      ring

end OZDI.FixedPair
