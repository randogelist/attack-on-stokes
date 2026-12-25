import Spine.PAP687.IntervalFubini
import Spine.PAP687.FiniteRank

/-!
PAP-687 downstream prelean: concrete finite endpoint kernel.

The kernel retains the translated integer interval, the divisor
coefficient, and the additive Fourier phase as separate data.
This is a finite identity layer only; no cancellation or
finite-rank approximation is asserted.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

/-- The interval selector for the product constraint A ≤ e*m < A+B. -/
def endpointAdmissible (A B : ℤ) (e : ℕ) (m : ℤ) : Prop :=
  A ≤ (e : ℤ) * m ∧ (e : ℤ) * m < A + B

/-- Geometric endpoint weight for a fixed divisor and additive phase. -/
def geometricEndpointWeight
    (A B : ℤ) (e : ℕ) (phase : ℤ → ℂ) : ℂ :=
  ∑ m ∈ Finset.Icc (A - B - 1) (A + B + 1),
    if endpointAdmissible A B e m then phase m else 0

/-- Finite endpoint kernel on divisor and Fourier-index sets. -/
def endpointKernel
    (E : Finset ℕ) (M : Finset ℤ) (A B : ℤ)
    (w : ℕ → ℂ) (phase : ℤ → ℂ) : ℕ → ℤ → ℂ :=
  fun e m =>
    if endpointAdmissible A B e m then w e * phase m else 0

/-- Exact finite pairing of the endpoint kernel. -/
def endpointKernelPairing
    (E : Finset ℕ) (M : Finset ℤ) (A B : ℤ)
    (w : ℕ → ℂ) (phase : ℤ → ℂ) : ℂ :=
  ∑ e ∈ E, ∑ m ∈ M, endpointKernel E M A B w phase e m

/-- Exact factorization of the finite endpoint pairing after swapping
the divisor and Fourier-index variables. -/
theorem endpointKernelPairing_swap
    (E : Finset ℕ) (M : Finset ℤ) (A B : ℤ)
    (w : ℕ → ℂ) (phase : ℤ → ℂ) :
    endpointKernelPairing E M A B w phase =
      ∑ m ∈ M, phase m *
        intervalCoefficient E A B m w := by
  classical
  unfold endpointKernelPairing endpointKernel endpointAdmissible
    intervalCoefficient
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  by_cases h : A ≤ (e : ℤ) * m ∧ (e : ℤ) * m < A + B <;>
    simp [h, mul_comm, mul_left_comm, mul_assoc]

/-- Any exact finite-rank decomposition of the endpoint kernel
can be passed to the generic bilinear receiver. -/
theorem endpointKernel_has_decomposition
    (E : Finset ℕ) (M : Finset ℤ) (A B : ℤ)
    (w : ℕ → ℂ) (phase : ℤ → ℂ)
    (D : KernelDecomposition
      (endpointKernel E M A B w phase)) :
    ∀ e m,
      endpointKernel E M A B w phase e m =
        (∑ j : Fin D.rank, D.left j e * D.right j m) +
          D.error e m :=
  D.exact_decomposition

end Erdos687Jacobs.Spine.PAP687
