import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring

/-! A common logarithmic response and normalization determine a real amplitude
on the connected positive half-line. -/

namespace AHVR

theorem eq_of_normalized_scalar_ode
    {f g response : ℝ → ℝ}
    (hf : ∀ a : ℝ, 0 < a → HasDerivAt f (response a * f a) a)
    (hg : ∀ a : ℝ, 0 < a → HasDerivAt g (response a * g a) a)
    (hg0 : ∀ a : ℝ, 0 < a → g a ≠ 0)
    (hf1 : f 1 = 1) (hg1 : g 1 = 1) (a : ℝ) (ha : 0 < a) :
    f a = g a := by
  have hquot (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun t => f t / g t) 0 x := by
    apply ((hf x hx).fun_div (hg x hx) (hg0 x hx)).congr_deriv
    rw [show response x * f x * g x - f x * (response x * g x) = 0 by ring, zero_div]
  have hc (x : ℝ) : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x := hasDerivAt_const x 1
  have hconst : Set.EqOn (fun t => f t / g t) (fun _ => (1 : ℝ)) (Set.Ioi 0) := by
    apply isOpen_Ioi.eqOn_of_deriv_eq (x := (1 : ℝ)) isPreconnected_Ioi
    · intro x hx
      exact (hquot x hx).differentiableAt.differentiableWithinAt
    · intro x _
      exact (hc x).differentiableAt.differentiableWithinAt
    · intro x hx
      exact (hquot x hx).deriv.trans (hc x).deriv.symm
    · exact Set.mem_Ioi.mpr (zero_lt_one : (0 : ℝ) < 1)
    · simp [hf1, hg1]
  have hv : f a / g a = 1 := hconst ha
  simpa only [one_mul] using (div_eq_iff (hg0 a ha)).mp hv

end AHVR
