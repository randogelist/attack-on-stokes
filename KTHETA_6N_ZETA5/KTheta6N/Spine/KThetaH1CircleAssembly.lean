import KTheta6N.Spine.KTArchField

/-!
Paper-aligned H1 assembly. CircleInteractionBound, the two potential caps,
and the scalar energy cap are explicit hypotheses. This file does not prove
any of those analytic estimates. Candidate only: no Lean run or audit.
-/
open Filter Finset
open scoped BigOperators
namespace KTheta.H1CircleAssembly
noncomputable section

/-- This is the paper's circle-smoothed pair estimate after scaling from
nodes xᵢ² to nodes (8n xᵢ)², including the 76n error. -/
def CircleInteractionBound (U : ℝ → ℝ) (I : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ x : Fin (6*n) → ℝ,
    (∀ i, 0 < x i) →
    (Matrix.vandermonde fun j => (8*(n:ℝ)*x j)^2).det ≠ 0 →
    2*Real.log (Matrix.vandermonde fun j => (8*(n:ℝ)*x j)^2).det ≤
      72*(n:ℝ)^2*Real.log (8*(n:ℝ)) +
        16*(n:ℝ)*(∑ i, U ((x i)^2)) - 64*(n:ℝ)^2*I + 76*(n:ℝ)

def TotalPotential (U : ℝ → ℝ) (t : ℝ) : ℝ :=
  2*U (t^2) + Stage3.Arch.compactField t

end
end KTheta.H1CircleAssembly
