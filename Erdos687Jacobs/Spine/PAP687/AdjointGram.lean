import Mathlib

/-!
PAP-687 downstream prelean: finite incidence operator, adjoint,
and Gram quadratic form.

All spaces are finite. The module supplies exact linear-algebra
interfaces only; the arithmetic entries and the restricted norm
estimate remain separate.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {α β : Type*}
variable [Fintype α] [Fintype β]

/-- Counting-measure complex inner product, linear in the first slot. -/
def finiteInner (f g : α → ℂ) : ℂ :=
  ∑ x : α, f x * star (g x)

/-- A finite matrix acting from α-indexed vectors to β-indexed vectors. -/
def finiteOperator (A : α → β → ℂ) (f : α → ℂ) : β → ℂ :=
  fun y => ∑ x : α, A x y * f x

/-- The Hilbert adjoint matrix, with conjugated entries. -/
def finiteAdjoint (A : α → β → ℂ) (g : β → ℂ) : α → ℂ :=
  fun x => ∑ y : β, star (A x y) * g y

/-- Exact finite adjoint identity. -/
theorem finiteOperator_adjoint
    (A : α → β → ℂ) (f : α → ℂ) (g : β → ℂ) :
    finiteInner (finiteOperator A f) g =
      finiteInner f (finiteAdjoint A g) := by
  classical
  unfold finiteInner finiteOperator finiteAdjoint
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp only [map_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  ring

/-- Gram kernel A*A on the source index set. -/
def finiteGram (A : α → β → ℂ) (x x' : α) : ℂ :=
  ∑ y : β, star (A x y) * A x' y

/-- The adjoint norm pairing is exactly the Gram quadratic form. -/
theorem finiteAdjoint_gram
    (A : α → β → ℂ) (g : β → ℂ) :
    finiteInner (finiteAdjoint A g) (finiteAdjoint A g) =
      ∑ x : α, ∑ x' : α,
        (∑ y : β, star (A x y) * A x' y) *
          g x' * star (g x) := by
  classical
  unfold finiteInner finiteAdjoint
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [map_sum]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x' hx' => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy => ?_
  ring

end Erdos687Jacobs.Spine.PAP687
