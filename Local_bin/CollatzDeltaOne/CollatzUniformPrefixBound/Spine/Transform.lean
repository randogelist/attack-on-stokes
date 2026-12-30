import CollatzUniformPrefixBound.Spine.Words
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

noncomputable section
namespace CollatzUniformPrefixBound
open Finset

/-- Cyclic convolution with counting measure. -/
def cyclicConv {D : ℕ} [NeZero D] (p s : ZMod D → ℝ) (x : ZMod D) : ℝ :=
  ∑ y, p y * s (x - y)

/-- Unnormalized finite Fourier transform, using the positive phase. -/
def cyclicFT {D : ℕ} [NeZero D] (f : ZMod D → ℝ) (a : ZMod D) : ℂ :=
  ∑ x, (f x : ℂ) * ZMod.stdAddChar (a * x)

end CollatzUniformPrefixBound
end
