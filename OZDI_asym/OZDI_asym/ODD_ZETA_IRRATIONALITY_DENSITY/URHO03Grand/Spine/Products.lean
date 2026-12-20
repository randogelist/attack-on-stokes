import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO03Grand.Spine.Completion
import LanglandsAssembly.GrandRHArithmeticSkeleton

/-!
The standard factors are indexed by an automorphic universe, independently
of the Grand labels. The completion identifies all its marks, including
the behavior at the boundary. Products are required only for labels not
already handled by the Dirichlet character presentation.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.O03

open LanglandsAssembly TheEndOfRH GrandReadout Infrastructure

/-- Only positive degrees qualify for the standard conjecture. -/
structure Factor (U : GrandRHArithmeticSkeleton.AutomorphicUniverse) where
  K : U.NumberField
  degree : ℕ
  positive : 0 < degree
  rep : U.Cuspidal K degree
  completed : GrandReadout.Completed (fun s => InCriticalStrip s ∧
    U.standardL K degree rep s = 0)

variable {U : GrandRHArithmeticSkeleton.AutomorphicUniverse}
    {Z : ℂ → Prop} {G : LanglandsFamily}

def Factor.mark (a : Factor U) (s : ℂ) : Prop :=
  InCriticalStrip s ∧ U.standardL a.K a.degree a.rep s = 0

theorem Factor.line (a : Factor U) (cx : GrandRHArithmeticSkeleton.GRAND_RH_on U)
    (s : ℂ) (hs : a.mark s) : s.re = (1 : ℝ) / 2 :=
  cx a.K a.degree a.positive a.rep s hs.1.1 hs.1.2 hs.2

/-- The factor list is fixed independently of the evaluation point. -/
def ProductAt (U : GrandRHArithmeticSkeleton.AutomorphicUniverse) (Z : ℂ → Prop) : Prop :=
  ∃ (n : ℕ) (u : Fin n → Factor U), ∀ s, Z s ↔ ∃ i, (u i).mark s

theorem ProductAt.completion (p : ProductAt U Z) :
    Nonempty (GrandReadout.Completed Z) := by
  obtain ⟨n, u, marks⟩ := p
  exact ⟨GrandReadout.Completed.prod (Z := fun i : Fin n => (u i).mark)
    (fun i => (u i).completed) marks⟩

theorem ProductAt.line (p : ProductAt U Z) (cx : GrandRHArithmeticSkeleton.GRAND_RH_on U) :
    ∀ s, Z s → s.re = (1 : ℝ) / 2 := by
  obtain ⟨n, u, marks⟩ := p
  intro s hs
  obtain ⟨i, hi⟩ := (marks s).mp hs
  exact (u i).line cx s hi

theorem ProductAt.input (p : ProductAt U Z) (cx : GrandRHArithmeticSkeleton.GRAND_RH_on U) :
    ∃ a : GrandReadout.Completed Z, Input a := by
  obtain ⟨a⟩ := p.completion
  exact ⟨a, (input_iff_line a).mpr (p.line cx)⟩

def ResidualProducts (G : LanglandsFamily)
    (U : GrandRHArithmeticSkeleton.AutomorphicUniverse) : Prop :=
  ∀ g, ¬ Nonempty (CharacterPresentation (G.nontrivialZero g)) →
    ProductAt U (G.nontrivialZero g)

theorem ResidualProducts.completions (p : ResidualProducts G U) : HasCompletions G := by
  intro g
  by_cases h : Nonempty (CharacterPresentation (G.nontrivialZero g))
  · obtain ⟨a⟩ := h
    exact ⟨a.object⟩
  · exact (p g h).completion

theorem ResidualProducts.data (p : ResidualProducts G U)
    (cx : GrandRHArithmeticSkeleton.GRAND_RH_on U) : GrandData G :=
  fun g h => (p g h).input cx

/-- A one-way transfer suffices when independent completions already
exist. Here the standard factor may depend on the individual zero. -/
def StandardCover (G : LanglandsFamily)
    (U : GrandRHArithmeticSkeleton.AutomorphicUniverse) : Prop :=
  ∀ g, ¬ Nonempty (CharacterPresentation (G.nontrivialZero g)) →
    ∀ s : ℂ, G.nontrivialZero g s → InCriticalStrip s ∧
      ∃ (K : U.NumberField) (n : ℕ), 0 < n ∧ ∃ π : U.Cuspidal K n,
        U.standardL K n π s = 0

theorem grand_of_cover (c : HasCompletions G) (cover : StandardCover G U)
    (cx : GrandRHArithmeticSkeleton.GRAND_RH_on U) : GrandData G := by
  intro g h
  obtain ⟨a⟩ := c g
  refine ⟨a, (input_iff_line a).mpr ?_⟩
  intro s hs
  obtain ⟨strip, K, n, pos, π, hz⟩ := cover g h s hs
  exact cx K n pos π s strip.1 strip.2 hz

end Secondgen.Admission.OddURH.O03

end
