import OddZeta.Uniform10r3.Spine.TriangleLimit

/-! The four lengths have offsets 1, 1, 1 and 0, respectively.
The normalization subtracts the logarithmic divergence exactly once. -/
noncomputable section
namespace UniformOddZeta.Distance
open Filter Topology

def fullEnergy (t : ℕ) (x : ℝ) : ℝ :=
  energy (poleEnd t) (6*t) (28*t+1) x

theorem energy_limit (x : ℝ) :
    Tendsto (fun t => fullEnergy t x / (8 * (M t:ℝ)^2) -
      2 * C x ^ 2 * Real.log (M t)) atTop (𝓝 (distanceCost x)) := by
  have h1 := triangle_limit (fun t => 6*t+(28*t+1)+6*t) 2 1 (by norm_num)
    (by intro t; unfold M; push_cast; ring) (by intro t; unfold poleEnd; omega)
  have h2 := triangle_limit (fun t => 28*t+1) (2*d) 1 (by norm_num [d])
    (by intro t; unfold M d; push_cast; ring) (by intro t; unfold poleEnd; omega)
  have h3 := triangle_limit (fun t => 6*t+(28*t+1)) (1+d) 1 (by norm_num [d])
    (by intro t; unfold M d; push_cast; ring) (by intro t; unfold poleEnd; omega)
  have h4 := triangle_limit (fun t => 6*t) (1-d) 0 (by norm_num [d])
    (by intro t; unfold M d; push_cast; ring) (by intro t; unfold poleEnd; omega)
  have he := ((h1.add (h2.const_mul (x^2))).sub ((h3.sub h4).const_mul (2*x))).div_const 8
  unfold distanceCost
  apply he.congr'
  refine Eventually.of_forall fun t => ?_
  rw [fullEnergy, energy_triangle, ← distance_log_coeff]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

#print axioms UniformOddZeta.Distance.energy_limit
end UniformOddZeta.Distance
