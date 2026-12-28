import PCD.Q3Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope

open Filter Topology
open PCD

namespace DimensionDomainBatch

/-- The first-order limit of the root in the q=3 formula. -/
private theorem scaled_root2 :
    Tendsto (fun d : ℕ => (d : ℝ) * (root2 d - 1)) atTop (𝓝 (Real.log 2)) := by
  have inv : Tendsto (fun d : ℕ => (d : ℝ)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  have slope := (Real.hasStrictDerivAt_const_rpow (by norm_num : (0 : ℝ) < 2) 0).hasDerivAt
  simpa [Function.comp_def, root2, smul_eq_mul] using slope.tendsto_slope_zero_right.comp inv

/-- The q=3 square-loop formula has leading term (2 log 2)/d as d grows. -/
theorem ising_square_loop_high_dimension :
    Tendsto (fun d : ℕ => (d : ℝ) * pSquare d) atTop (𝓝 (2 * Real.log 2)) := by
  have inv : Tendsto (fun d : ℕ => (d : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have root : Tendsto (fun d => root2 d) atTop (𝓝 1) := by
    simpa [root2, Function.comp_def] using
      (Real.hasStrictDerivAt_const_rpow (by norm_num : (0 : ℝ) < 2) 0).hasDerivAt.continuousAt.tendsto.comp inv
  have v : Tendsto (fun d => vB d) atTop (𝓝 0) := by
    simpa [vB, Pi.div_def] using ((root.sub_const 1).const_mul 2).div (root.const_sub 2) (by norm_num)
  have dv : Tendsto (fun d : ℕ => (d : ℝ) * vB d) atTop (𝓝 (2 * Real.log 2)) := by
    convert ((scaled_root2.const_mul 2).div (root.const_sub 2) (by norm_num)) using 1
    · ext d
      dsimp [vB]
      ring
    · norm_num
  have t : Tendsto (fun d => tB d) atTop (𝓝 0) := by
    simpa [tB, Pi.div_def] using ((root.sub_const 1).const_mul 2).div (root.const_sub 4) (by norm_num)
  have dt : Tendsto (fun d : ℕ => (d : ℝ) * tB d) atTop (𝓝 (2 * Real.log 2 / 3)) := by
    convert ((scaled_root2.const_mul 2).div (root.const_sub 4) (by norm_num)) using 1
    · ext d
      dsimp [tB]
      ring
    · norm_num
  have ratio : Tendsto (fun d => tRatio d) atTop (𝓝 0) := by
    simpa [tRatio] using t.div_const (tB 2)
  have dratio : Tendsto (fun d : ℕ => (d : ℝ) * tRatio d) atTop
      (𝓝 ((2 * Real.log 2 / 3) / tB 2)) := by
    simpa [tRatio, mul_div_assoc] using dt.div_const (tB 2)
  have corr : Tendsto deltaSquare atTop (𝓝 0) := by
    have h := (((dratio.mul (ratio.pow 3)).sub (ratio.pow 4)).div_const 2).mul_const (Real.log (3 / 2))
    have hzero : Tendsto (fun d : ℕ =>
        ((d : ℝ) * tRatio d * tRatio d ^ 3 - tRatio d ^ 4) / 2 * Real.log (3 / 2))
        atTop (𝓝 0) := by simpa using h
    apply hzero.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd
    dsimp [deltaSquare]
    rw [Nat.cast_sub hd]
    push_cast
    ring
  have expCorr : Tendsto (fun d => Real.exp (deltaSquare d)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp corr
  have vs : Tendsto (fun d => vSquare d) atTop (𝓝 0) := by
    simpa [vSquare] using v.mul expCorr
  have dvs : Tendsto (fun d : ℕ => (d : ℝ) * vSquare d) atTop (𝓝 (2 * Real.log 2)) := by
    simpa [vSquare, mul_assoc] using dv.mul expCorr
  simpa [pSquare, Pi.div_def, mul_div_assoc] using dvs.div (vs.const_add 1) (by norm_num)

end DimensionDomainBatch

#print axioms DimensionDomainBatch.ising_square_loop_high_dimension
