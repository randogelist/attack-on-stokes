import Spine.Statement
import Spine.FourierCancel

/-! The angular marginal of the harmonic Dirichlet energy.
Physical frequency n is shared by the cosine and sine coefficients. -/

namespace SteklovOdd

open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

noncomputable def angularSupport (p : TrigPoly) : Finset ℕ :=
  p.1.support ∪ p.2.support.image Nat.succ

noncomputable def sineCoeff (p : TrigPoly) (n : ℕ) : ℝ :=
  if n = 0 then 0 else p.2 (n - 1)

noncomputable def angularWeight (n m : ℕ) : ℝ :=
  ((n : ℝ) * (m : ℝ)) / ((n : ℝ) + (m : ℝ))

noncomputable def angularEntry (p : TrigPoly) (n m : ℕ) (x : ℝ) : ℝ :=
  angularWeight n m *
    ((p.1 n * p.1 m + sineCoeff p n * sineCoeff p m) * Real.cos (((n : ℝ) - (m : ℝ)) * x) +
      (sineCoeff p n * p.1 m - p.1 n * sineCoeff p m) * Real.sin (((n : ℝ) - (m : ℝ)) * x))

noncomputable def angularEnergy (p : TrigPoly) (x : ℝ) : ℝ :=
  ∑ n ∈ angularSupport p, ∑ m ∈ angularSupport p, angularEntry p n m x

theorem continuous_angularEntry (p : TrigPoly) (n m : ℕ) : Continuous (angularEntry p n m) := by
  have hc : Continuous (fun x : ℝ => ((n : ℝ) - (m : ℝ)) * x) :=
    continuous_const.mul continuous_id
  exact continuous_const.mul ((continuous_const.mul (Real.continuous_cos.comp hc)).add
    (continuous_const.mul (Real.continuous_sin.comp hc)))

theorem continuous_angularEnergy (p : TrigPoly) : Continuous (angularEnergy p) :=
  continuous_finsetSum _ fun n _ =>
    continuous_finsetSum _ fun m _ => continuous_angularEntry p n m

theorem angularEnergy_periodic (p : TrigPoly) :
    Function.Periodic (angularEnergy p) (2 * Real.pi) := by
  intro x
  have h (n m : ℕ) : angularEntry p n m (x + 2 * Real.pi) = angularEntry p n m x := by
    simp only [angularEntry, sub_mul, Real.cos_sub, Real.sin_sub]
    simp only [mul_add,
      Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  simp only [angularEnergy, h]

end SteklovOdd
