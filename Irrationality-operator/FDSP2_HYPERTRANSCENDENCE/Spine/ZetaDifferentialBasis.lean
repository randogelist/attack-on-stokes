import FDSP2_HYPERTRANSCENDENCE.Spine.ZetaJoint
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Differential transcendence basis of the zeta shift family

This endpoint states the differential-basis criterion using actual analytic
iterated derivative germs and generation of the corresponding fraction field.
The derivation on the mathematical field of meromorphic functions is d/ds.
There is no abstract Differential typeclass instance asserted on the whole
unrestricted germ ring. The criterion is formulated with the actual jet
family, so both independence and spanning are checked by Lean.
-/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Hyper

/-- The order-zero function underlying each proposed basis element. -/
def zetaShift (h : ℂ) : ℂ → ℂ := fun s => riemannZeta (s + h)

/-- The certified jets really are the iterated derivatives of the order-zero
shift functions, with derivative taken in the complex variable s. -/
theorem zetaShift_jet_realization (h : ℂ) (m : ℕ) :
    germ (iteratedDeriv m (zetaShift h)) = zetaJetGerm (h,m) := by
  unfold zetaShift zetaJetGerm
  exact congrArg germ (iteratedDeriv_comp_add_const m riemannZeta h)

/-- The field generated over K by all zeta derivative jets. -/
def zetaDifferentialAdjoin :
    IntermediateField zetaJointCoefficientField ZetaJointAmbient :=
  IntermediateField.adjoin zetaJointCoefficientField (Set.range zetaJointValue)

private theorem ordinary_value_mem_diffAdjoin (u : Option NonZetaOrdinary) :
    nonZetaValue u ∈ zetaDifferentialAdjoin := by
  let v : zetaJointCoefficientField :=
    ⟨nonZetaValue u, IntermediateField.subset_adjoin ℂ (Set.range nonZetaValue) (Set.mem_range_self u)⟩
  exact zetaDifferentialAdjoin.algebraMap_mem v

private theorem zeta_value_mem_diffAdjoin (j : ZetaJointIndex) :
    zetaJointValue j ∈ zetaDifferentialAdjoin :=
  IntermediateField.subset_adjoin zetaJointCoefficientField (Set.range zetaJointValue) (Set.mem_range_self j)

/-- Each element of the generated germ algebra maps into the field generated
by K and all zeta jets. -/
private theorem zeta_generated_mem_diffAdjoin (u : ZetaJointGenerated) :
    algebraMap ZetaJointGenerated ZetaJointAmbient u ∈ zetaDifferentialAdjoin := by
  rcases u with ⟨x,hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
      rcases hx with ⟨i,rfl⟩
      rcases i with j | u
      · exact zeta_value_mem_diffAdjoin j
      · exact ordinary_value_mem_diffAdjoin u
  | algebraMap r =>
      change algebraMap ZetaJointGenerated ZetaJointAmbient
          (algebraMap ℂ ZetaJointGenerated r) ∈ zetaDifferentialAdjoin
      rw [← IsScalarTower.algebraMap_apply ℂ ZetaJointGenerated ZetaJointAmbient,
        IsScalarTower.algebraMap_apply ℂ zetaJointCoefficientField ZetaJointAmbient]
      exact zetaDifferentialAdjoin.algebraMap_mem _
  | add x y hx hy hx' hy' =>
      change algebraMap ZetaJointGenerated ZetaJointAmbient
          (⟨x,hx⟩ + ⟨y,hy⟩) ∈ zetaDifferentialAdjoin
      rw [map_add]
      exact zetaDifferentialAdjoin.add_mem hx' hy'
  | mul x y hx hy hx' hy' =>
      change algebraMap ZetaJointGenerated ZetaJointAmbient
          (⟨x,hx⟩ * ⟨y,hy⟩) ∈ zetaDifferentialAdjoin
      rw [map_mul]
      exact zetaDifferentialAdjoin.mul_mem hx' hy'

/-- The actual ambient fraction field is generated over K by the zeta jets. -/
theorem zetaDifferentialAdjoin_eq_top :
    zetaDifferentialAdjoin = ⊤ := by
  apply top_unique
  intro z _
  obtain ⟨x,y,_,rfl⟩ := IsFractionRing.div_surjective ZetaJointGenerated z
  exact zetaDifferentialAdjoin.div_mem
    (zeta_generated_mem_diffAdjoin x) (zeta_generated_mem_diffAdjoin y)

/-- A jet-form differential transcendence basis: the indexed actual analytic
derivatives of the shifts are algebraically independent, their field adjoin
is the whole generated ambient field, and the basis index has continuum size.

This is the concrete criterion for a differential transcendence basis of
the field generated differentially by the shifts over the ordinary
nontrivial L-function field. -/
theorem ZETA_DIFF_TRANSCENDENCE_BASIS :
    (∀ h : ℂ, ∀ m : ℕ,
      germ (iteratedDeriv m (zetaShift h)) = zetaJetGerm (h,m)) ∧
    AlgebraicIndependent zetaJointCoefficientField zetaJointValue ∧
    zetaDifferentialAdjoin = ⊤ ∧
    Cardinal.mk ℂ = Cardinal.continuum := by
  exact ⟨zetaShift_jet_realization, ZETA_JOINT_ALGIND,
    zetaDifferentialAdjoin_eq_top, Cardinal.mk_complex⟩

#print axioms zetaShift_jet_realization
#print axioms zetaDifferentialAdjoin_eq_top
#print axioms ZETA_DIFF_TRANSCENDENCE_BASIS

end NumberTheory.FrontdoorSpecialisation2.Hyper
end
