import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrand
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandClusters

/-!
# WX-04 from the local Euler identity, growth and qualitative root counts

This separate target uses the earlier H-04 construction. The callers below
supply neither limits at the anchors, nor a uniform inverse-square tail,
nor the speed of convergence of any root. They still have to exhibit the
selected completions and the finite clusters with the correct multiplicities.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandReadout

open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms

/-- The full expansion and the compact limits refer to the same polynomials. -/
theorem LocalEuler.readings {Z : ℂ → Prop} {D : Completion Z} {E : EulerData}
    (h : LocalEuler D E) (growth : D.Growth) (counts : ∀ N, Clusters D E N) :
    D.FullExpansion ∧ D.CompactLimits E.stat := by
  let W := fun N => (counts N).window h
  exact ⟨full_of_polynomials W h.germBound.anchors (h.germBound.smallTail growth W),
    compact_of_windows W⟩

variable (D : ∀ g, Completion (selectedFamilies.grand.nontrivialZero g))
    (E : selectedFamilies.grand.Datum → EulerData)
    (euler : ∀ g, LocalEuler (D g) (E g))
    (growth : ∀ g, (D g).Growth)
    (counts : ∀ g N, Clusters (D g) (E g) N)

/-- H-04 with the statistic of the finite Euler polynomials. -/
def selected_model_h4_of_euler :
    ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG D g)
      (arithmetic (E g).stat) :=
  selected_model_h4 D E (fun g N => (counts g N).window (euler g))
    (fun g => (euler g).germBound.anchors)
    (fun g => (euler g).germBound.smallTail (growth g) (fun N => (counts g N).window (euler g)))

/-- H-04 with the pre-existing selected statistic. Its independent match
is still needed, separately for every compact test. -/
def selected_h4_of_euler (matchP : TestMatch E) :
    ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG D g) (aG g) :=
  selected_h4 D E (fun g N => (counts g N).window (euler g))
    (fun g => (euler g).germBound.anchors)
    (fun g => (euler g).germBound.smallTail (growth g) (fun N => (counts g N).window (euler g)))
    matchP

include euler growth counts

theorem selected_euler_budget_iff (matchP : TestMatch E) :
    (∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG D g j - aG g j) ≤ 1) ↔
      ∀ g, WX06.MeanTest (bG g) (fG D g) (aG g) :=
  WX06.selected_grand_iff_meanTest (bG := bG) (fG := fG D) (aG := aG)
    (selected_h4_of_euler D E euler growth counts matchP)

/-- The selected H-04 argument enters the seven-input theorem directly. -/
theorem selected_root_of_euler {bM fM aM : selectedFamilies.motivic.marked.Object → ℕ → ℝ}
    (matchP : TestMatch E)
    (h1 : ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand))
    (h2 : ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked)
    (h3 : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke)
    (h5 : ∀ m, AxisReadout (selectedFamilies.motivic.marked.nontrivialZero m) (bM m) (fM m) (aM m))
    (h6 : ∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG D g j - aG g j) ≤ 1)
    (h7 : ∀ m, ∀ J : ℕ, ∃ j ≥ J, bM m j * (fM m j - aM m j) ≤ 1) :
    UNIVERSAL_RH selectedUniversal :=
  selected_b_tier_root (bG := bG) (fG := fG D) (aG := aG) (bM := bM) (fM := fM) (aM := aM)
    h1 h2 h3 (selected_h4_of_euler D E euler growth counts matchP) h5 h6 h7

#print axioms DyadicCount.tail_bound
#print axioms DyadicCount.smallTail
#print axioms Counting.count_le
#print axioms CircleGrowth.dyadic
#print axioms Taylor.poly_eval
#print axioms Taylor.remainder
#print axioms Approximation.jet
#print axioms EulerData.block_tail
#print axioms LocalEuler.germBound
#print axioms GermBound.estimate
#print axioms GermBound.smallTail
#print axioms LocalEuler.resolved
#print axioms Clusters.window
#print axioms LocalEuler.readings
#print axioms selected_model_h4_of_euler
#print axioms selected_h4_of_euler
#print axioms selected_euler_budget_iff
#print axioms selected_root_of_euler

end Secondgen.Admission.OddURH.GrandReadout

end
