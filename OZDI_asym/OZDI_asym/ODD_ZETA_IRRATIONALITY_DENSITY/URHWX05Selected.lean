import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Model

/-!
# WX-05 and WX-I05 on the selected motivic family

The chosen family is fixed throughout. Only the marked objects need a
model from outside. The active reflection route uses no model at all.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open TheEndOfRH TheEndOfRH.RHAxioms

abbrev Motivic := selectedFamilies.motivic

/-- This is the remaining supplier for the matched-completion route.
Objects with a critical zero still require a model. -/
def ResidualModels := ∀ m : Motivic.Object, Nonempty (Mark Motivic m) → Model Motivic m

def extendModels (supply : ResidualModels) (m : Motivic.Object) : Model Motivic m := by
  classical
  exact if h : Nonempty (Mark Motivic m) then supply m h else unitModel h

def bM (_ : Motivic.Object) : ℕ → ℝ := oddAnchor

def fM (supply : ResidualModels) (m : Motivic.Object) : ℕ → ℝ :=
  (extendModels supply m).completed.full

def aM (supply : ResidualModels) (m : Motivic.Object) : ℕ → ℝ :=
  reading (extendModels supply m).arithmetic.data.statistic

/-- H-05 at the exact predicate of the retained seven-input root. -/
def selected_motivic_readout (supply : ResidualModels) :
    ∀ m, AxisReadout (selectedFamilies.motivic.marked.nontrivialZero m)
      (bM m) (fM supply m) (aM supply m) :=
  fun m => (extendModels supply m).axis

theorem selected_reflection_of_models (supply : ResidualModels) :
    ∀ m, ReflectLeft (selectedFamilies.motivic.marked.nontrivialZero m) :=
  fun m => (selected_motivic_readout supply m).reflectLeft

/-- WX-I05 has a separate route with no completion or Euler expansion. -/
theorem selected_motivic_reflection (test : ∀ m, SampleTest Motivic m) :
    ∀ m, ReflectLeft (selectedFamilies.motivic.marked.nontrivialZero m) :=
  fun m => sampleTest_iff.mp (test m)

theorem selected_reflection_of_grids (G : Motivic.Object → Grids)
    (test : ∀ m, (G m).comparison Motivic m) :
    ∀ m, ReflectLeft (selectedFamilies.motivic.marked.nontrivialZero m) :=
  selected_motivic_reflection fun m => (G m).samples (test m)

theorem selected_reflection_of_threshold (G : Motivic.Object → Grids)
    (fine : ∀ m, (G m).fine) (test : ∀ m, (G m).threshold Motivic m) :
    ∀ m, ReflectLeft (selectedFamilies.motivic.marked.nontrivialZero m) :=
  selected_motivic_reflection fun m => (G m).threshold_samples (fine m) (test m)

theorem selected_atoms_iff :
    (∀ m, HasAtoms Motivic m) ↔
      ∀ m, ReflectLeft (selectedFamilies.motivic.marked.nontrivialZero m) :=
  forall_congr' fun m => atoms_iff Motivic m

end Secondgen.Admission.OddURH.WX05

end
