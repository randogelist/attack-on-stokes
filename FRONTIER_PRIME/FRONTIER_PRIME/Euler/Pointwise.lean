import FRONTIER_PRIME.Euler.CompletionDivisor
import FRONTIER_PRIME.Euler.GenusConvergence

/-! Local uniformity follows from a pointwise factorization and the
summable inverse squares of the actual zeros of the completion. -/
namespace FrontierPrime.Expanded
open TheEndOfRH
attribute [local instance] kFieldNumberField
set_option autoImplicit false

theorem E09_of_pointwise {m n : ℕ} (F : DedekindContinuation (KField m n)) {Q : ℂ → ℂ}
    (hd : Differentiable ℂ Q)
    (hc : ∀ z : ℂ, 0 < z.re → z ≠ 1 → Q z =
      completed (rCount m n) (cCount m n) (logDiscK m n) F.value z)
    (hs : ∀ z, Q (1 - z) = Q z)
    (hsum : Summable (fun i : EntireZeroIndex Q => (‖i.1.val‖⁻¹)^2))
    (hf : ∃ A B : ℂ, ∀ z : ℂ, Q z = exponential A B z *
      ∏' i : EntireZeroIndex Q, genusFactor i.1.val z) : E09_HadamardProduct F := by
  obtain ⟨A,B,h⟩ := hf
  refine E09_of_entire_factorization F hd hc hs ⟨A,B,?_⟩
  exact (genus_with_exponential (fun i : EntireZeroIndex Q => i.1.val) hsum A B).congr_right
    (fun z _ => (h z).symm)

end FrontierPrime.Expanded
