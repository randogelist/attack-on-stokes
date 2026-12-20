import FRONTIER_PRIME.ExpandedAnalysis
import FRONTIER_PRIME.Euler.Continuation
import FRONTIER_PRIME.Euler.Growth

/-! A single construction per field suffices. Existence of a continuation
is already part of the frozen fieldwise zero law. The construction of its
Hadamard product is a separate mathematical obligation. -/
namespace FrontierPrime.Expanded
open TheEndOfRH
attribute [local instance] kFieldNumberField
set_option autoImplicit false

theorem E09_family_of_one
    (construct : ∀ m n : ℕ, 2 ≤ m → 2 ∣ m → 1 ≤ n → Squarefree n → Nat.Coprime n m →
      Nonempty (DedekindContinuation (KField m n)) →
        ∃ F : DedekindContinuation (KField m n), E09_HadamardProduct F) :
    E09_Family := by
  intro m n hm he hn hs hc F
  obtain ⟨G, hG⟩ := construct m n hm he hn hs hc ⟨F⟩
  exact hadamard_transport G F hG

theorem E12_of_E09 (h : E09_Family) : E12_UniformPsi :=
  E12_of_E10 (E10_family_of_E09 h)

theorem E16_of_E09 (h : E09_Family) : E16_RequestedStatements :=
  E16_of_E12 (E12_of_E09 h)

/-- Analytic construction still to be supplied. It is not a new CX. -/
def CompletionData {m n : ℕ} (F : DedekindContinuation (KField m n)) : Prop :=
  ∃ Q : ℂ → ℂ, Differentiable ℂ Q ∧
    (∀ z : ℂ, 0 < z.re → z ≠ 1 → Q z =
      completed (rCount m n) (cCount m n) (logDiscK m n) F.value z) ∧
    (∀ z : ℂ, Q (1 - z) = Q z) ∧ DyadicGrowth Q ∧
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ SubquadraticRealPart g ∧
      ∀ z : ℂ, Q z = Complex.exp (g z) *
        ∏' i : EntireZeroIndex Q, genusFactor i.1.val z

theorem E09_of_completion_data {m n : ℕ} {F : DedekindContinuation (KField m n)}
    (h : CompletionData F) : E09_HadamardProduct F := by
  obtain ⟨Q,hd,hc,hs,hg,hq⟩ := h
  exact E09_of_quotient F hd hc hs hg hq

/-- For the conditional tail, one may construct the witness after fixing
the fieldwise zero law. The unconditional depth and hit proofs are unchanged. -/
theorem FRONTIER_PRIME_FINAL_OF_COMPLETIONS
    (construct : ∀ m n : ℕ, 2 ≤ m → 2 ∣ m → 1 ≤ n → Squarefree n → Nat.Coprime n m →
      FieldRH (KField m n) →
        ∃ F : DedekindContinuation (KField m n), CompletionData F) :
    E02_DepthStatement ∧ E03_HitStatement ∧ (CX_DedekindGRH → E15_RealTailStatement) := by
  apply FRONTIER_PRIME_FINAL_OF_PRIME_POWER_GOAL
  intro hCX
  have h9 : E09_Family := by
    refine E09_family_of_one ?_
    intro m n hm he hn hs hc _
    obtain ⟨F,hF⟩ := construct m n hm he hn hs hc (hCX (KField m n))
    exact ⟨F, E09_of_completion_data hF⟩
  exact E12_prime_power_goal_of_uniform (E12_of_E09 h9) hCX

end FrontierPrime.Expanded
