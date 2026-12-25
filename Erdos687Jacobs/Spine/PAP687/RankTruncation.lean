import Spine.PAP687.FiniteRank
import Spine.PAP687.EndpointErrorBudget

/-!
PAP-687 prelean: finite-rank truncation receiver with an explicit
uniform kernel error envelope.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {A B ι : Type*}
variable [Fintype A] [Fintype B] [Fintype ι]

/-- Kernel induced by a finite collection of separated terms. -/
def rankTruncation
    (J : Finset ι) (left : ι → A → ℂ) (right : ι → B → ℂ) :
    A → B → ℂ :=
  fun a b => ∑ j ∈ J, left j a * right j b

/-- The exact remainder after finite-rank truncation. -/
def truncationError
    (W : A → B → ℂ)
    (J : Finset ι) (left : ι → A → ℂ) (right : ι → B → ℂ) :
    A → B → ℂ :=
  fun a b => W a b - rankTruncation J left right a b

/-- Exact pointwise reconstruction from truncation plus remainder. -/
theorem rankTruncation_add_error
    (W : A → B → ℂ)
    (J : Finset ι) (left : ι → A → ℂ) (right : ι → B → ℂ)
    (a : A) (b : B) :
    W a b =
      rankTruncation J left right a b +
        truncationError W J left right a b := by
  simp [truncationError]

/-- An explicit envelope for the truncation error certifies the
uniform approximation quality. -/
def truncationErrorCertificate
    (W : A → B → ℂ)
    (J : Finset ι) (left : ι → A → ℂ) (right : ι → B → ℂ)
    (ε : ℝ) : Prop :=
  ∀ a b, ‖truncationError W J left right a b‖ ≤ ε

end Erdos687Jacobs.Spine.PAP687
