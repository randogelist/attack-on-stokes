import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHecke

/-!
# The other six abstract readout inputs do not imply WX-01

The test family has a Grand mark and a Hecke mark on the line at
different heights. It is an instance of the data signature only.
It says nothing about failure of coverage for the intended selection.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX01.Scope

open MeasureTheory LanglandsAssembly TheEndOfRH

def single : StripLFamily where
  Object := Unit
  value := fun _ s => s - 1/2
  holomorphic := fun _ => differentiableOn_id.sub (differentiableOn_const _)
  nonzero := by
    intro _
    refine ⟨(1 : ℂ)/4, ?_, ?_⟩ <;> norm_num [InCriticalStrip]

/-- Every literal continuation remains present, independently of the extra object. -/
def enlarged : StripLFamily where
  Object := Unit ⊕ LiteralDedekindValue
  value := Sum.elim single.value trivialHeckeSector.value
  holomorphic := by
    rintro (u | d)
    · exact single.holomorphic u
    · exact trivialHeckeSector.holomorphic d
  nonzero := by
    rintro (u | d)
    · exact single.nonzero u
    · exact trivialHeckeSector.nonzero d

def testFamily : RHFamilyData where
  grand := {
    Datum := Unit
    nontrivialZero := fun _ s => s = 1/2 + Complex.I
    primeStatistic := fun _ _ _ => 0
    zeroStatistic := fun _ _ => 0 }
  hecke := enlarged
  dedekind := literalDedekindFamily
  finiteHecke := trivialHeckeSector
  artin := ⟨Unit, fun _ _ => 0⟩
  motivic := single

private theorem single_mark (u : Unit) (s : ℂ) :
    single.marked.nontrivialZero u s ↔ s = 1/2 := by
  change InCriticalStrip s ∧ s - 1/2 = 0 ↔ s = 1/2
  exact ⟨fun h => sub_eq_zero.mp h.2, by rintro rfl; norm_num [InCriticalStrip]⟩

/-- Each singleton has a unit atom at its actual centered ordinate.
It contributes zero to every off-axis integral. -/
private def onAxis {Z : ℂ → Prop} (c : ℂ) (hc : c.re = 1/2)
    (mark : ∀ s, Z s ↔ s = c) : AxisReadout Z oddAnchor 0 0 where
  divisor := Measure.dirac (0, c.im)
  grows := oddAnchor_grows
  atom := by
    intro s hs hne
    exact (hne ((congrArg Complex.re ((mark s).mp hs)).trans hc)).elim
  support := by
    rw [ae_dirac_eq]
    change ∃ s, Z s ∧ (0 : ℝ) = s.re - 1/2
    exact ⟨c, (mark c).mpr rfl, by simp [hc]⟩
  integrable := fun _ => integrable_dirac (by simp)
  gap := fun _ => by simp [integral_dirac, axisKernel]

/-- H-02 through H-07 for this signature. Both sectors use the same
zero readings and the last bound holds for every starting index. -/
theorem other_six :
    ZeroCover (dedekindMarked literalDedekindFamily) testFamily.hecke.marked ∧
    Nonempty (FiniteHeckeDedekindProduct literalDedekindFamily testFamily.finiteHecke) ∧
    (∀ g, Nonempty (AxisReadout (testFamily.grand.nontrivialZero g) oddAnchor 0 0)) ∧
    (∀ m, Nonempty (AxisReadout (testFamily.motivic.marked.nontrivialZero m) oddAnchor 0 0)) ∧
    (∀ J : ℕ, ∃ j ≥ J, oddAnchor j * ((0 : ℝ) - 0) ≤ 1) := by
  refine ⟨?_, ⟨trivialSector_product⟩, ?_, ?_, fun J => ⟨J, le_rfl, by simp⟩⟩
  · intro d ρ hz
    exact ⟨Sum.inr d, hz⟩
  · intro g
    exact ⟨onAxis (1/2 + Complex.I) (by norm_num) (fun _ => Iff.rfl)⟩
  · intro m
    exact ⟨onAxis (1/2) (by norm_num) (single_mark m)⟩

theorem no_cover :
    ¬ ZeroCover testFamily.hecke.marked (grandMarked testFamily.grand) := by
  intro cover
  obtain ⟨g, hg⟩ := cover (Sum.inl ()) (1/2) ((single_mark () _).mpr rfl)
  change (1 : ℂ)/2 = 1/2 + Complex.I at hg
  have he := congrArg Complex.im hg
  norm_num at he

#print axioms other_six
#print axioms no_cover

end Secondgen.Admission.OddURH.WX01.Scope

end
