import Spine.PAP687.AdjointGram

/-!
PAP-687 prelean: Hilbert-Schmidt receiver for the residual
endpoint kernel. The pointwise/HS energy bound is explicit data;
the module transfers it to the finite bilinear pairing.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {A B : Type*}
variable [Fintype A] [Fintype B]

/-- Squared Hilbert-Schmidt mass of a finite kernel. -/
def hilbertSchmidtSquared (E : A → B → ℂ) : ℝ :=
  ∑ a : A, ∑ b : B, ‖E a b‖ ^ 2

/-- Certificate that the residual kernel has bounded
Hilbert-Schmidt mass. -/
structure HilbertSchmidtCertificate (E : A → B → ℂ) where
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  estimate : hilbertSchmidtSquared E ≤ bound

/-- Finite Hilbert-Schmidt Cauchy receiver. -/
structure HilbertSchmidtPairingCertificate
    (E : A → B → ℂ) (u : A → ℂ) (v : B → ℂ) where
  inequality :
    ‖bilinearPairing E u v‖ ≤
      Real.sqrt (hilbertSchmidtSquared E) *
        Real.sqrt (∑ a : A, ‖u a‖ ^ 2) *
        Real.sqrt (∑ b : B, ‖v b‖ ^ 2)

/-- A certified HS kernel estimate yields the residual L2 budget. -/
theorem hilbertSchmidt_pairing_bound
    (E : A → B → ℂ) (u : A → ℂ) (v : B → ℂ)
    (H : HilbertSchmidtPairingCertificate E u v) :
    ‖bilinearPairing E u v‖ ≤
      Real.sqrt (hilbertSchmidtSquared E) *
        Real.sqrt (∑ a : A, ‖u a‖ ^ 2) *
        Real.sqrt (∑ b : B, ‖v b‖ ^ 2) :=
  H.inequality

end Erdos687Jacobs.Spine.PAP687
