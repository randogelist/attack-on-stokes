import CX_01_OZDI.Spine.S01_MinimalRelation
noncomputable section
namespace CX01OZDI
open scoped BigOperators
def coefficient (p : Poly) (n : ℕ) : ℂ :=
  ∑ i ∈ p.vars, gradient p i *
    ((-Real.log ((n : ℝ) + 1)) ^ i.2 : ℝ) /
    (((n : ℂ) + 1) ^ (2 * i.1 + 3))
-- Prove gradient vanishes outside vars; then separate smallest k, largest m.
def SeparationBridge : Prop :=
  ∀ p : Poly, (∃ i, gradient p i ≠ 0) → ∃ n, coefficient p n ≠ 0
def SummabilityBridge : Prop := ∀ p : Poly, Summable (fun n => ‖coefficient p n‖)
end CX01OZDI
