import CollatzDeltaOne.PotentialImprovement.Spine.AnalyticFunctions

namespace CollatzDeltaOne.PotentialImprovement

set_option backward.isDefEq.respectTransparency false in
theorem logDerivativeMul (f g : ℝ → ℝ) (k a b : ℝ)
    (hf : HasDerivAt f (a*f k) k)
    (hg : HasDerivAt g (b*g k) k) :
    HasDerivAt (fun x => f x*g x) ((a+b)*(f k*g k)) k := by
  have he : (a*f k)*g k + f k*(b*g k) = (a+b)*(f k*g k) := by ring
  have h := hf.mul hg
  rw [he] at h
  exact h

theorem logDerivativePow (f : ℝ → ℝ) (k a : ℝ) (n : ℕ)
    (hf : HasDerivAt f (a*f k) k) :
    HasDerivAt (fun x => f x^n) ((n:ℝ)*a*f k^n) k := by
  induction n with
  | zero => simpa using (hasDerivAt_const k (1:ℝ))
  | succ n ih =>
    have h := logDerivativeMul (fun x => f x^n) f k ((n:ℝ)*a) a
      ih hf
    rw [Nat.cast_succ]
    have he : ((n:ℝ)*a+a)*(f k^n*f k) = ((n:ℝ)+1)*a*(f k^n*f k) := by ring
    simpa only [pow_succ, he] using h

end CollatzDeltaOne.PotentialImprovement
