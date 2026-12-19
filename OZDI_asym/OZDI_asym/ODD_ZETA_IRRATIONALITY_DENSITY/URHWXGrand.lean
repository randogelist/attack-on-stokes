import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandPolynomial
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Grand

/-!
# WX-04 PreLean entry point

The two H-04 constructions use the same normalized completion and the same
fixed divisor at all anchors. Only the second uses the selected statistic.
The actual arithmetic data and estimates for each selected object are
parameters. The WX-06 estimate stays separate.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandReadout

open Filter LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open scoped Topology

/-- Revision 5 uses just one implication on each side of the line.
No statement about central marks or matching prime statistics is needed. -/
theorem selected_reflection_of_sides (H : selectedFamilies.grand.Datum → ℂ → ℂ)
    (fe : ∀ g, FunctionalEquation (H g))
    (left : ∀ g (s : ℂ), s.re < 1/2 → selectedFamilies.grand.nontrivialZero g s →
      H g (PoissonLelong.center s) = 0)
    (right : ∀ g (t : ℂ), 1/2 < t.re → H g (PoissonLelong.center t) = 0 →
      selectedFamilies.grand.nontrivialZero g t) :
    ∀ g, ReflectLeft (selectedFamilies.grand.nontrivialZero g) :=
  fun g => (fe g).reflectLeft_of_sides (left g) (right g)

/-- In particular, the full mark correspondence suffices for WX-I04. -/
theorem selected_reflection (H : selectedFamilies.grand.Datum → ℂ → ℂ)
    (fe : ∀ g, FunctionalEquation (H g))
    (marks : ∀ g s, selectedFamilies.grand.nontrivialZero g s ↔ H g (PoissonLelong.center s) = 0) :
    ∀ g, ReflectLeft (selectedFamilies.grand.nontrivialZero g) :=
  fun g => (fe g).reflectLeft (marks g)

def bG (_ : selectedFamilies.grand.Datum) : ℕ → ℝ := oddAnchor

def aG (g : selectedFamilies.grand.Datum) : ℕ → ℝ :=
  arithmetic (selectedFamilies.grand.primeStatistic g)

/-- Agreement to vanishing error at each fixed test suffices. -/
def TestMatch (E : selectedFamilies.grand.Datum → EulerData) : Prop :=
  ∀ g j N, Tendsto (fun X => selectedFamilies.grand.primeStatistic g X (oddTest j N) -
    (E g).stat X (oddTest j N)) atTop (𝓝 0)

theorem TestMatch.of_eq {E : selectedFamilies.grand.Datum → EulerData}
    (h : ∀ g X j N, selectedFamilies.grand.primeStatistic g X (oddTest j N) =
      (E g).stat X (oddTest j N)) : TestMatch E := by
  intro g j N
  simp only [h, sub_self]
  exact tendsto_const_nhds

variable (D : ∀ g, Completion (selectedFamilies.grand.nontrivialZero g))
    (E : selectedFamilies.grand.Datum → EulerData)
    (W : ∀ g N, RootWindow (D g) (E g) N)
    (jets : ∀ g, AnchorLimits (D g) (E g))
    (tail : ∀ g, SmallTail (W g))

def fG (g : selectedFamilies.grand.Datum) : ℕ → ℝ := (D g).full

/-- Literal H-04 using the constructed finite statistic. -/
def selected_model_h4 :
    ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG D g)
      (arithmetic (E g).stat) :=
  fun g => (D g).readout (full_of_polynomials (W g) (jets g) (tail g))
    (compact_of_windows (W g))

/-- Literal H-04 using the statistic already attached to the selected g. -/
def selected_h4 (matchP : TestMatch E) :
    ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG D g) (aG g) :=
  fun g => (D g).readout (full_of_polynomials (W g) (jets g) (tail g))
    ((D g).transfer (compact_of_windows (W g)) (matchP g))

include W jets tail

theorem selected_arithmetic_eq (matchP : TestMatch E) (g : selectedFamilies.grand.Datum) :
    aG g = arithmetic (E g).stat := by
  funext j
  have hf := full_of_polynomials (W g) (jets g) (tail g)
  have hc := compact_of_windows (W g)
  exact ((D g).arithmetic_eq hf ((D g).transfer hc (matchP g)) j).trans
    ((D g).arithmetic_eq hf hc j).symm

/-- Hand precisely these sequences to the existing WX-06 comparison. -/
theorem selected_budget_iff (matchP : TestMatch E) :
    (∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG D g j - aG g j) ≤ 1) ↔
      ∀ g, WX06.MeanTest (bG g) (fG D g) (aG g) :=
  WX06.selected_grand_iff_meanTest (bG := bG) (fG := fG D) (aG := aG)
    (selected_h4 D E W jets tail matchP)

/-- Insert H-04 into the original root. Every other supplier is explicit. -/
theorem selected_root {bM fM aM : selectedFamilies.motivic.marked.Object → ℕ → ℝ}
    (matchP : TestMatch E)
    (h1 : ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand))
    (h2 : ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked)
    (h3 : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke)
    (h5 : ∀ m, AxisReadout (selectedFamilies.motivic.marked.nontrivialZero m) (bM m) (fM m) (aM m))
    (h6 : ∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG D g j - aG g j) ≤ 1)
    (h7 : ∀ m, ∀ J : ℕ, ∃ j ≥ J, bM m j * (fM m j - aM m j) ≤ 1) :
    UNIVERSAL_RH selectedUniversal :=
  selected_b_tier_root (bG := bG) (fG := fG D) (aG := aG) (bM := bM) (fM := fM) (aM := aM)
    h1 h2 h3 (selected_h4 D E W jets tail matchP) h5 h6 h7

#print axioms FunctionalEquation.reflectLeft_iff_extra
#print axioms FunctionalEquation.order_eq
#print axioms Completion.centered
#print axioms oscillating_no_limit
#print axioms EulerData.stat_congr
#print axioms compact_of_windows
#print axioms polynomial_identity
#print axioms full_of_polynomials
#print axioms Completion.gap
#print axioms selected_reflection_of_sides
#print axioms selected_reflection
#print axioms selected_model_h4
#print axioms selected_h4
#print axioms selected_arithmetic_eq
#print axioms selected_budget_iff
#print axioms selected_root

end Secondgen.Admission.OddURH.GrandReadout

end
