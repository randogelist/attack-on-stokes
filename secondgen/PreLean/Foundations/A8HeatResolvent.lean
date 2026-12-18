import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# A8 — Heat-resolvent Laplace identity

The finite atomic kernels are fixed here. The measure-valued theorem
will use Fubini with the bound exp(-(1-|z|)t), for |z|<1.
-/

noncomputable section
open scoped BigOperators

namespace Secondgen.Foundations.A8

/-- Finite atomic heat transform. -/
def heat {ι : Type*} (s : Finset ι)
    (weight location : ι → ℂ) (t : ℂ) : ℂ :=
  ∑ i ∈ s, weight i * Complex.exp (-t * location i)

/-- Finite atomic resolvent transform. -/
def resolvent {ι : Type*} (s : Finset ι)
    (weight location : ι → ℂ) (z : ℂ) : ℂ :=
  ∑ i ∈ s, weight i / (1 - z * location i)

end Secondgen.Foundations.A8
