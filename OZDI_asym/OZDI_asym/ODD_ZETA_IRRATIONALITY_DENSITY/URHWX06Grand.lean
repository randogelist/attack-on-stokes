import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Cases

/-!
# WX-06, stage 4. Selected Grand budget

The target has the exact quantifiers and readings of h6. The mean test is
an equivalent formulation. The arithmetic route is a sufficient condition
and does not require the mean test on the transferred objects.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open Filter LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHNativeAnalyticClosure

variable {bG fG aG : selectedFamilies.grand.Datum → ℕ → ℝ}
    {T : AutomorphicData} {I : Set T.Datum}

/-- No coverage, arithmetic model or motivic assumption is used in this equivalence. -/
theorem selected_grand_iff_meanTest
    (G : ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG g) (aG g)) :
    (∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG g j - aG g j) ≤ 1) ↔
      ∀ g, MeanTest (bG g) (fG g) (aG g) := by
  change (∀ g, Budget (bG g) (fG g) (aG g)) ↔ _
  exact forall_congr' fun g => budget_iff_meanTest (G g)

/-- Pure arithmetic route. No signed comparison is assumed here. -/
theorem selected_grand_sparse_of_image
    (G : ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG g) (aG g))
    (image : ∀ g, RightImage (selectedFamilies.grand.nontrivialZero g) T I)
    (tail : ExponentialTail T) (obs : TaylorObstruction T)
    (estimate : ImageEstimate T I) :
    ∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG g j - aG g j) ≤ 1 :=
  fun g => budget_of_image (G g) (image g) tail obs estimate

/-- Each object can take its own branch and its own successful anchors. -/
theorem selected_grand_sparse
    (G : ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG g) (aG g))
    (classify : ∀ g, CasesFor (selectedFamilies.grand.nontrivialZero g)
      (bG g) (fG g) (aG g) T I)
    (P : PrimeCayleyContinuationInputs T) (estimate : ImageEstimate T I) :
    ∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG g j - aG g j) ≤ 1 :=
  fun g => budget_of_cases (G g) (classify g) P.exponentialTail P.taylorObstruction estimate

/-- A failing Grand object forces divergence on one specific residual index.
No image estimate is assumed in this direction. -/
theorem selected_failure
    (G : ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG g) (aG g))
    (classify : ∀ g, CasesFor (selectedFamilies.grand.nontrivialZero g)
      (bG g) (fG g) (aG g) T I)
    (P : PrimeCayleyContinuationInputs T)
    (fail : ¬ (∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG g j - aG g j) ≤ 1)) :
    ∃ g, ¬ Budget (bG g) (fG g) (aG g) ∧
      ∃ d ∈ residualImage T I, (∃ t, NontrivialZero T d t ∧ 1/2 < t.re) ∧
        ∃ M : ℕ, ∀ m ≥ M, ∀ C : ℝ, ∀ᶠ n in atTop,
          C < PrefixEnergy (finitePrimeLaguerre T d) (radius m) n := by
  obtain ⟨g, hg⟩ := not_forall.mp fail
  refine ⟨g, hg, ?_⟩
  have h := classify g
  unfold CasesFor at h
  rcases h with germ | removal | test | image
  · exact (hg (budget_of_character_germ (G g) germ)).elim
  · exact (hg (budget_of_removal (G g) removal)).elim
  · exact (hg ((budget_iff_meanTest (G g)).mpr test)).elim
  · exact obstruction_of_failure (G g) image P.exponentialTail P.taylorObstruction hg

end Secondgen.Admission.OddURH.WX06

end
