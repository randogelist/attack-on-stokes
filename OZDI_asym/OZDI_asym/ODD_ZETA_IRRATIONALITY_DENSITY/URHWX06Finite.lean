import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Unit
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Persistence
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXI06Grand

/-!
# WX-06 / WX-I06. Finite tests on the selected Grand family

The direct route uses no full or critical trace. The replay uses exactly
the three sequences in GrandReadout.selected_h4. For the arithmetic image
only uncleared indices require a polynomial estimate.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open Filter GrandReadout LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHNativeAnalyticClosure
open scoped Topology

/-- Sufficient part of the moving-count theorem from local uniform convergence.
There is no growing-disk approximation premise. -/
theorem line_of_movingCount {Z : ℂ → Prop} (D : Completion Z) (E : EulerData)
    (converge : TendstoLocallyUniformly (fun X : ℕ => fun w : ℂ => (E.poly X).eval w)
      D.H atTop)
    (test : ∃ᶠ X in atTop, movingCount E X ≤ 1) :
    ∀ s, Z s → s.re = (1:ℝ)/2 :=
  line_of_windowTest D.fe (fun s => (D.marks s).mp)
    (persistent_of_local (D := D) (E := E) converge) (windowTest_of_moving test)

variable (D : ∀ g, Completion (selectedFamilies.grand.nontrivialZero g))
    (E : selectedFamilies.grand.Datum → EulerData)

/-- On the supplied WX-04 readouts, the fixed-disk condition is exact. -/
theorem selected_budget_iff_windows
    (W : ∀ g N, RootWindow (D g) (E g) N)
    (jets : ∀ g, AnchorLimits (D g) (E g)) (tail : ∀ g, SmallTail (W g))
    (matchP : TestMatch E) :
    (∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG D g j - aG g j) ≤ 1) ↔
      ∀ g, WindowTest (E g) := by
  change (∀ g, Budget (bG g) (fG D g) (aG g)) ↔ _
  exact forall_congr' fun g =>
    budget_iff_windowTest (selected_h4 D E W jets tail matchP g) (W g)

/-- Apply the exact selected H-04 and supply H-06 from the prescribed cutoff. -/
theorem selected_root_of_movingCount
    (W : ∀ g N, RootWindow (D g) (E g) N)
    (jets : ∀ g, AnchorLimits (D g) (E g)) (tail : ∀ g, SmallTail (W g))
    (matchP : TestMatch E)
    (test : ∀ g, ∃ᶠ X in atTop, movingCount (E g) X ≤ 1)
    {bM fM aM : selectedFamilies.motivic.marked.Object → ℕ → ℝ}
    (h1 : ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand))
    (h2 : ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked)
    (h3 : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke)
    (h5 : ∀ m, AxisReadout (selectedFamilies.motivic.marked.nontrivialZero m) (bM m) (fM m) (aM m))
    (h7 : ∀ m, ∀ J : ℕ, ∃ j ≥ J, bM m j * (fM m j - aM m j) ≤ 1) :
    UNIVERSAL_RH selectedUniversal := by
  have h6 : ∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG D g j - aG g j) ≤ 1 :=
    (selected_budget_iff_windows D E W jets tail matchP).mpr
      (fun g => windowTest_of_moving (test g))
  exact GrandReadout.selected_root D E W jets tail matchP h1 h2 h3 h5 h6 h7

variable {S : AutomorphicData}

/-- The model and local identities supply the map. A successful finite
test is needed only if regularity and removal do not already apply. -/
def GrandImage.of_windows (P : PrimeCayleyContinuationInputs S)
    (encode : selectedFamilies.grand.Datum → S.Datum)
    (matchesG : ∀ g, UnitMatch (D g) S (encode g))
    (strip : ∀ g s, selectedFamilies.grand.nontrivialZero g s → 1/2 < s.re →
      s.re < 1 ∧ S.poleFactor (encode g) s ≠ 0)
    (test : ∀ g, ¬ (RegularRight (S.standardL (encode g)) ∧
        AfterRemoval (S.standardL (encode g))) →
      Persistent (D g).H (E g) ∧ WindowTest (E g)) : GrandImage := by
  apply GrandImage.of_diskMatch P encode (fun g => (matchesG g).diskMatch (strip g))
  intro g h
  obtain ⟨persist, good⟩ := test g h
  exact ((matchesG g).energy_iff_line P).mpr
    (line_of_windowTest (D g).fe (fun s => ((D g).marks s).mp) persist good)

/-- Revision 5, section 41.2. Motivic detection allows the same Grand
model, transfer and residual bounds on both sides. -/
theorem selected_root_shared_image (G : GrandImage) (C : DownwardProviders selectedFamilies)
    (rhoG : ∀ g, ReflectLeft (selectedFamilies.grand.nontrivialZero g))
    (rhoM : ∀ m, ReflectLeft (selectedFamilies.motivic.marked.nontrivialZero m))
    (detect : ∀ m s, selectedFamilies.motivic.marked.nontrivialZero m s → 1/2 < s.re →
      ∃ g, ∃ t : ℂ, selectedFamilies.grand.nontrivialZero g t ∧ 1/2 < t.re) :
    UNIVERSAL_RH selectedUniversal := by
  have transfer : ∀ m, RightImage (selectedFamilies.motivic.marked.nontrivialZero m)
      G.model G.indices := by
    intro m s hs hp
    obtain ⟨g, t, ht, hr⟩ := detect m s hs hp
    exact G.image g t ht hr
  exact selected_urh_with_grand_image C rhoG rhoM G transfer G.inputs G.bounds

/-- Use the range construction on residual Grand objects and the existing
Dedekind-to-Grand cover for motivic marks detected on the right. -/
theorem selected_root_of_residual_windows
    (C : DownwardProviders selectedFamilies)
    (P : PrimeCayleyContinuationInputs S)
    (encode : selectedFamilies.grand.Datum → S.Datum)
    (matchesG : ∀ g, UnitMatch (D g) S (encode g))
    (strip : ∀ g s, selectedFamilies.grand.nontrivialZero g s → 1/2 < s.re →
      s.re < 1 ∧ S.poleFactor (encode g) s ≠ 0)
    (test : ∀ g, ¬ (RegularRight (S.standardL (encode g)) ∧
        AfterRemoval (S.standardL (encode g))) →
      Persistent (D g).H (E g) ∧ WindowTest (E g))
    (rhoM : ∀ m, ReflectLeft (selectedFamilies.motivic.marked.nontrivialZero m))
    (literal : ∀ m s, selectedFamilies.motivic.marked.nontrivialZero m s → 1/2 < s.re →
      ∃ L, (dedekindMarked literalDedekindFamily).nontrivialZero L s) :
    UNIVERSAL_RH selectedUniversal := by
  let G := GrandImage.of_windows D E P encode matchesG strip test
  apply selected_root_shared_image G C (fun g => (D g).fe.reflectLeft (D g).marks) rhoM
  intro m s hs hp
  obtain ⟨L, hL⟩ := literal m s hs hp
  obtain ⟨g, hg⟩ := C.dedekind_cover L s hL
  exact ⟨g, s, hg, hp⟩

end Secondgen.Admission.OddURH.WX06

end
