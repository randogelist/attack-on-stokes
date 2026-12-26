import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.DirichletToGrand.Spine.Reduction
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.DirichletToGrand.Spine.Criterion
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.DirichletToGrand.Spine.Expansion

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

/-- Only the factors that appear in ResidualBound are tested. -/
def OnResidual (G : LanglandsFamily) (A : AutomorphicData) (R : G.Datum → Row A)
    (Q : A.Datum → Prop) : Prop :=
  ∀ g, ¬ Supported (G.nontrivialZero g) →
    ∀ i, ¬ Supported (NontrivialZero A ((R g).factor i)) → Q ((R g).factor i)

def SquareIndex (G : LanglandsFamily) (A : AutomorphicData) (R : G.Datum → Row A) : Prop :=
  OnResidual G A R (fun d => SquareBlocks (shortLaguerre A d))

theorem residual_of_square_index {R : G.Datum → Row A}
    (P : PrimeCayleyContinuationInputs A)
    (test : SquareIndex G A R) : ResidualBound G A R := by
  intro g hg i hi
  let d := (R g).factor i
  exact finite_of_blocks P d
    (Disk.pole_expansion (P.continuation.analytic d) (P.continuation.centerNonzero d))
    (test g hg i hi)

theorem square_index_of_residual {R : G.Datum → Row A}
    (P : PrimeCayleyContinuationInputs A)
    (boundary : OnResidual G A R (fun d => BoundaryDecay (P.continuation.regularized d)))
    (bound : ResidualBound G A R) : SquareIndex G A R := by
  intro g hg i hi
  exact blocks_of_finite P _ (boundary g hg i hi) (bound g hg i hi)

/-- This equivalence does not require the Dirichlet premise or a row cover. -/
theorem square_index_iff_residualBound {R : G.Datum → Row A}
    (P : PrimeCayleyContinuationInputs A)
    (boundary : OnResidual G A R (fun d => BoundaryDecay (P.continuation.regularized d))) :
    SquareIndex G A R ↔ ResidualBound G A R :=
  ⟨residual_of_square_index P, square_index_of_residual P boundary⟩

/-- Sufficiency uses only the forward analytic hypotheses. -/
theorem selected_grand_of_square_index
    (hd : FullDirichlet) (R : selectedFamilies.grand.Datum → Row A)
    (mirror : ∀ g, ¬ Supported (selectedFamilies.grand.nontrivialZero g) →
      ReflectLeft (selectedFamilies.grand.nontrivialZero g))
    (cover : Covers selectedFamilies.grand A R)
    (P : PrimeCayleyContinuationInputs A)
    (test : SquareIndex selectedFamilies.grand A R) :
    TheEndOfRH.GRAND_RH selectedFamilies.grand :=
  selected_grand_of_full hd R mirror cover P (residual_of_square_index P test)

/-- The reverse Taylor bound follows from exactness of the continuation. -/
theorem selected_grand_iff_square_index
    (hd : FullDirichlet) (R : selectedFamilies.grand.Datum → Row A)
    (completion : ∀ g, ¬ Supported (selectedFamilies.grand.nontrivialZero g) →
      Nonempty (GrandReadout.Completed (selectedFamilies.grand.nontrivialZero g)))
    (rows : ExactRows selectedFamilies.grand A R)
    (P : PrimeCayleyContinuationInputs A)
    (disk : GrandRHTaylorEquivalence.ContinuationDiskExactness A P.continuation)
    (boundary : OnResidual selectedFamilies.grand A R
      (fun d => BoundaryDecay (P.continuation.regularized d))) :
    TheEndOfRH.GRAND_RH selectedFamilies.grand ↔ SquareIndex selectedFamilies.grand A R :=
  (selected_grand_iff_residual hd R completion rows P
    (GrandRHTaylorEquivalence.noRightZeroTaylorControl_of_continuation A P.continuation disk)).trans
      (square_index_iff_residualBound P boundary).symm

/-- Allow all exponential thresholds instead of the fixed linear one.
The choice of block can depend on the factor and threshold. -/
def SquareRateIndex (G : LanglandsFamily) (A : AutomorphicData) (R : G.Datum → Row A) : Prop :=
  OnResidual G A R (fun d => SquareRates (shortLaguerre A d))

theorem square_rates_iff_residualBound {R : G.Datum → Row A}
    (P : PrimeCayleyContinuationInputs A) :
    SquareRateIndex G A R ↔ ResidualBound G A R := by
  have he (d : A.Datum) := rates_iff_finite P d
    (Disk.pole_expansion (P.continuation.analytic d) (P.continuation.centerNonzero d))
  constructor
  · intro test g hg i hi
    exact (he ((R g).factor i)).mp (test g hg i hi)
  · intro bound g hg i hi
    exact (he ((R g).factor i)).mpr (bound g hg i hi)

theorem selected_grand_iff_square_rates
    (hd : FullDirichlet) (R : selectedFamilies.grand.Datum → Row A)
    (completion : ∀ g, ¬ Supported (selectedFamilies.grand.nontrivialZero g) →
      Nonempty (GrandReadout.Completed (selectedFamilies.grand.nontrivialZero g)))
    (rows : ExactRows selectedFamilies.grand A R)
    (P : PrimeCayleyContinuationInputs A)
    (disk : GrandRHTaylorEquivalence.ContinuationDiskExactness A P.continuation) :
    TheEndOfRH.GRAND_RH selectedFamilies.grand ↔ SquareRateIndex selectedFamilies.grand A R :=
  (selected_grand_iff_residual hd R completion rows P
    (GrandRHTaylorEquivalence.noRightZeroTaylorControl_of_continuation A P.continuation disk)).trans
      (square_rates_iff_residualBound P).symm

def DiagonalIndex (G : LanglandsFamily) (A : AutomorphicData) (R : G.Datum → Row A) : Prop :=
  OnResidual G A R (fun d => DiagonalBlocks (shortLaguerre A d))

theorem diagonal_iff_residualBound {R : G.Datum → Row A}
    (P : PrimeCayleyContinuationInputs A) :
    DiagonalIndex G A R ↔ ResidualBound G A R := by
  rw [← square_rates_iff_residualBound P]
  constructor
  · intro test g hg i hi
    exact (diagonal_iff_rates _).mp (test g hg i hi)
  · intro test g hg i hi
    exact (diagonal_iff_rates _).mpr (test g hg i hi)

#print axioms diagonal_iff_residualBound

#print axioms square_rates_iff_residualBound
#print axioms selected_grand_iff_square_rates

#print axioms Disk.pole_expansion
#print axioms laguerre_six
#print axioms bounded_six
#print axioms Phases.square_returns
#print axioms LeadingTerms.no_blocks
#print axioms residual_of_square_index
#print axioms square_index_iff_residualBound
#print axioms selected_grand_of_square_index
#print axioms selected_grand_iff_square_index

#print axioms grand_iff_unsupported
#print axioms obstruction
#print axioms grand_iff_residual
#print axioms selected_grand_of_full
#print axioms selected_grand_iff_residual

end Secondgen.Admission.OddURH.DirichletToGrand

end
