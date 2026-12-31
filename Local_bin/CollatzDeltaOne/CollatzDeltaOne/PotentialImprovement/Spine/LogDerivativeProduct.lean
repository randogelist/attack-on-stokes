import CollatzDeltaOne.PotentialImprovement.Spine.AnalyticFunctions

namespace CollatzDeltaOne.PotentialImprovement

theorem logDerivativeMul (f g : ℝ → ℝ) (k a b : ℝ)
    (hf : HasDerivAt f (a*f k) k)
    (hg : HasDerivAt g (b*g k) k) :
    HasDerivAt (fun x => f x*g x) ((a+b)*(f k*g k)) k := by
  convert hf.mul hg using 1 <;> ring

theorem logDerivativePow (f : ℝ → ℝ) (k a : ℝ) (n : ℕ)
    (hf : HasDerivAt f (a*f k) k) :
    HasDerivAt (fun x => f x^n) ((n:ℝ)*a*f k^n) k := by
  induction n with
  | zero => simpa using (hasDerivAt_const k (1:ℝ))
  | succ n ih =>
    have h := logDerivativeMul (fun x => f x^n) f k ((n:ℝ)*a) a
      (by convert ih using 1 <;> ring) hf
    convert h using 1 <;> simp [pow_succ, Nat.cast_succ] <;> ring

end CollatzDeltaOne.PotentialImprovement
