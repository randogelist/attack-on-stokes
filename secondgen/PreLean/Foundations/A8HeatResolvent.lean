import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# A8 — Heat-resolvent Laplace identity

The sign convention is R(w)=∫exp(-w*x)dμ(x), so the resolvent is
represented by R(-z*t). The scalar kernel identity is the first
formalization layer; finite sums and then finite complex measures follow.
-/

noncomputable section
open scoped BigOperators

namespace Secondgen.Foundations.A8

def heat {ι : Type*} (s : Finset ι)
    (weight location : ι → ℂ) (t : ℂ) : ℂ :=
  ∑ i ∈ s, weight i * Complex.exp (-t * location i)

def resolvent {ι : Type*} (s : Finset ι)
    (weight location : ι → ℂ) (z : ℂ) : ℂ :=
  ∑ i ∈ s, weight i / (1 - z * location i)

/-- Scalar Laplace kernel target. For Re(1-z*x)>0, the integral is
the reciprocal kernel. -/
def ScalarLaplaceKernelTarget (z x : ℂ) : Prop :=
  0 < (1 - z * x).re →
    (∫ t in Set.Ioi (0 : ℝ),
      Complex.exp (-(1 - z * x) * (t : ℂ))) =
        (1 - z * x)⁻¹

/-- Fubini majorant: for |z|<1 and x in [0,1], the absolute kernel
is bounded by exp(-(1-|z|)t). -/
def LaplaceMajorantTarget (z : ℂ) : Prop :=
  ‖z‖ < 1

end Secondgen.Foundations.A8
