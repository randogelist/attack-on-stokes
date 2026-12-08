import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.Contracts_uncompiled

/-!
# AX06 sub-axioms

These are explicit propositions, not global axiom declarations.
They concern the exact FDSP2 family and the actual signed digit term.
None asserts injectivity, finite fibers, or the AX06 endpoint.
-/

noncomputable section
open scoped BigOperators
namespace NumberTheory.FrontdoorSpecialisation2

/-- The actual signed contribution, with AX03's relationShift unfolded.
This is definitionally equal to ax06DifferenceTerm in the native candidate. -/
def ax06SubspineTerm {b : ℕ} {σ : ℝ} (g : DirichletLIndex →₀ ℂ)
    (c d : FrontdoorCode b σ) (j : ℕ) : ℂ :=
  ((ax06SignedDigit c d j : ℂ) / (NumberTheory.Frontdoor.denom b (j + 1) : ℂ)) *
    g.sum (fun i z => z * dirichletLValue i (j + 1))

def ax06SubspineTail {b : ℕ} {σ : ℝ} (g : DirichletLIndex →₀ ℂ)
    (c d : FrontdoorCode b σ) (j : ℕ) : ℂ :=
  ∑' n : ℕ, ax06SubspineTerm g c d (n + (j + 1))

/-- SA01 (B06.1–B06.3): actual signed series difference and prefix split.
The proof-bearing realization uses AX04 and AX05 for summability. -/
def AX06_SA01_SIGNED_EXPANSION : Prop :=
  ∀ (b : ℕ) (σ : ℝ), 2 ≤ b → 0 < σ → σ < 1 →
    ∀ (g : DirichletLIndex →₀ ℂ) (c d : FrontdoorCode b σ) (j : ℕ),
      (∀ n : ℕ, n < j → c.1 n = d.1 n) →
      dirichletAffineValue b σ g d - dirichletAffineValue b σ g c =
        ax06SubspineTerm g c d j + ax06SubspineTail g c d j

/-- SA02 (B06.4–B06.6): for each nonzero coefficient vector there is one
cutoff beyond which the first signed term strictly dominates the actual
tail in norm, whenever the indicated digit differs. No fiber statement
or affine-value inequality is included in this hypothesis. -/
def AX06_SA02_LATE_DOMINANCE : Prop :=
  ∀ (b : ℕ) (σ : ℝ), 2 ≤ b → 0 < σ → σ < 1 →
    ∀ g : DirichletLIndex →₀ ℂ, g ≠ 0 →
      ∃ J : ℕ, ∀ (c d : FrontdoorCode b σ) (j : ℕ),
        J ≤ j → c.1 j ≠ d.1 j →
        ‖ax06SubspineTail g c d j‖ < ‖ax06SubspineTerm g c d j‖

/-- SA03 (B06.9): exact constant-coordinate and scalar transport identity.
The final finite-fiber result is not a field of this proposition. -/
def AX06_SA03_OPTION_SCALAR_IDENTITY (K : Type*) [Field K] [Algebra K ℂ] : Prop :=
  ∀ (b : ℕ) (σ : ℝ) (h : Option DirichletLIndex →₀ K) (c : FrontdoorCode b σ),
    Finsupp.linearCombination K (dirichletLWithOne b σ c) h =
      algebraMap K ℂ (h none) +
        dirichletAffineValue b σ (ax06ComplexCoefficients K h) c

end NumberTheory.FrontdoorSpecialisation2
