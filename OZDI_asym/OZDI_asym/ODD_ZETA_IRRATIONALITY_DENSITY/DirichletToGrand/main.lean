import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.DirichletToGrand.Spine.Reduction

/-!
The selected Grand family is not assumed to be automorphic. Its realization
and the arithmetic inequality are separate hypotheses. The all-character
premise is written out to avoid adding a cross-package dependency.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.DirichletToGrand

open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.GrandRHArithmeticSkeleton
open LanglandsAssembly.GrandRHNativeAnalyticClosure

variable {G : LanglandsFamily} {A : AutomorphicData}

/-- On rows with genuine completions, reflection follows from the
functional equation, without an estimate for the dual datum. -/
theorem mirror_of_completion {Z : ℂ → Prop} (a : GrandReadout.Completed Z) :
    ReflectLeft Z := by
  intro s hs _
  exact ⟨1 - star s, a.reflect_mark hs, by simp⟩

/-- Only right-hand marks on rows not supported by Dirichlet twists
have to be identified. No degree or conductor bound is required. -/
def ExactRows (G : LanglandsFamily) (A : AutomorphicData) (R : G.Datum → Row A) : Prop :=
  ∀ g, ¬ Supported (G.nontrivialZero g) →
    ∀ s : ℂ, (1 : ℝ) / 2 < s.re → (G.nontrivialZero g s ↔ (R g).marks s)

theorem grand_iff_residual {R : G.Datum → Row A}
    (hd : DIRICHLET_GRH)
    (mirror : ∀ g, ¬ Supported (G.nontrivialZero g) → ReflectLeft (G.nontrivialZero g))
    (rows : ExactRows G A R) (P : PrimeCayleyContinuationInputs A)
    (control : NoRightZeroTaylorControl A) :
    TheEndOfRH.GRAND_RH G ↔ ResidualBound G A R := by
  have cover : Covers G A R := fun g hg s hs hr => (rows g hg s hr).mp hs
  have back : ReadsBack G A R := by
    intro g hg i _ s hs hr
    exact (rows g hg s hr).mpr (Or.inr ⟨i, hs⟩)
  exact ⟨residual_of_grand back P.exponentialTail control,
    grand_of_residual hd mirror cover P⟩

/-- The selected target in the forward direction. No reverse identification
or reverse Taylor estimate is used. -/
theorem selected_grand_of_full
    (hd : FullDirichlet) (R : selectedFamilies.grand.Datum → Row A)
    (mirror : ∀ g, ¬ Supported (selectedFamilies.grand.nontrivialZero g) →
      ReflectLeft (selectedFamilies.grand.nontrivialZero g))
    (cover : Covers selectedFamilies.grand A R)
    (P : PrimeCayleyContinuationInputs A)
    (bound : ResidualBound selectedFamilies.grand A R) :
    TheEndOfRH.GRAND_RH selectedFamilies.grand :=
  grand_of_residual (primitive_of_full hd) mirror cover P bound

/-- Reversible form for the selected family with exact right-hand products. -/
theorem selected_grand_iff_residual
    (hd : FullDirichlet) (R : selectedFamilies.grand.Datum → Row A)
    (completion : ∀ g, ¬ Supported (selectedFamilies.grand.nontrivialZero g) →
      Nonempty (GrandReadout.Completed (selectedFamilies.grand.nontrivialZero g)))
    (rows : ExactRows selectedFamilies.grand A R)
    (P : PrimeCayleyContinuationInputs A)
    (control : NoRightZeroTaylorControl A) :
    TheEndOfRH.GRAND_RH selectedFamilies.grand ↔
      ResidualBound selectedFamilies.grand A R := by
  refine grand_iff_residual (primitive_of_full hd) ?_ rows P control
  intro g hg
  obtain ⟨a⟩ := completion g hg
  exact mirror_of_completion a

#print axioms grand_iff_unsupported
#print axioms obstruction
#print axioms grand_iff_residual
#print axioms selected_grand_of_full
#print axioms selected_grand_iff_residual

end Secondgen.Admission.OddURH.DirichletToGrand

end
