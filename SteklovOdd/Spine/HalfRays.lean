import Spine.HalfPolar
import Spine.HalfBox

/-! The radial energy of a rescaled sector integrates to the angular
energy between its two rays. The identity also covers zero width. -/

namespace SteklovOdd

open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

noncomputable def rayCost (p : TrigPoly) (a l r : ℝ) : ℝ :=
  l * r * (∫ x in (0 : ℝ)..Real.pi,
    polarRadial p r (a + l * x) ^ 2 + polarTangent p r (a + l * x) ^ 2)

private noncomputable def rayDensity (p : TrigPoly) (a l r x : ℝ) : ℝ :=
  r * (polarRadial p r (a + l * x) ^ 2 + polarTangent p r (a + l * x) ^ 2)

private theorem continuous_rayDensity (p : TrigPoly) (a l : ℝ) :
    Continuous (Function.uncurry (rayDensity p a l)) := by
  have hc : Continuous (fun z : ℝ × ℝ => (z.1, a + l * z.2)) :=
    continuous_fst.prodMk (continuous_const.add (continuous_const.mul continuous_snd))
  exact continuous_fst.mul ((((continuous_polarRadial p).comp hc).pow 2).add
    (((continuous_polarTangent p).comp hc).pow 2))

private theorem rayCost_eq (p : TrigPoly) (a l : ℝ) :
    rayCost p a l = fun r => l * ∫ x in (0 : ℝ)..Real.pi, rayDensity p a l r x := by
  funext r
  unfold rayCost rayDensity
  rw [intervalIntegral.integral_const_mul, mul_assoc]

theorem continuous_rayCost (p : TrigPoly) (a l : ℝ) : Continuous (rayCost p a l) := by
  rw [rayCost_eq]
  exact continuous_const.mul (continuous_half_integral (continuous_rayDensity p a l))

theorem rayCost_total (p : TrigPoly) (a l : ℝ) :
    (∫ r in (0 : ℝ)..1, rayCost p a l r) =
      ∫ y in a..a + l * Real.pi, angularEnergy p y := by
  have he (x : ℝ) :
      (∫ r in (0 : ℝ)..1, rayDensity p a l r x) = angularEnergy p (a + l * x) :=
    (angularEnergy_radial p (a + l * x)).symm
  rw [rayCost_eq, intervalIntegral.integral_const_mul,
    half_integral_swap (continuous_rayDensity p a l)]
  simp only [he]
  exact half_angular_substitution (angularEnergy p) a l

end SteklovOdd
