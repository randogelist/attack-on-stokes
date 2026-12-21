import FRONTIER_PRIME.Euler.UnitMoments

/-! E09 reduced to reflection of the explicit generator sum on the Dirichlet box. -/
namespace FrontierPrime.Expanded
open MeasureTheory TheEndOfRH NumberField NumberField.InfinitePlace
open NumberField.Units.dirichletUnitTheorem
attribute [local instance] kFieldNumberField
set_option autoImplicit false
noncomputable section

namespace IdealOrbit

attribute [local instance] logAction logAction_measurable logAction_invariant

variable (K : Type) [Field K] [NumberField K]

def unitHaar : Measure (logSpace K) := Classical.choose (generatorTrace_spec K)

instance unitHaar_finite : IsFiniteMeasure (unitHaar K) :=
  (Classical.choose_spec (generatorTrace_spec K)).1

theorem unitHaar_chart :
    MeasurePreserving (archChart K) (volume.prod (unitHaar K))
      (volume.restrict (logCylinder (archChart K) (unitBox K))) :=
  (Classical.choose_spec (generatorTrace_spec K)).2.1

theorem unitHaar_restrict :
    ∃ c : NNReal, unitHaar K = c • (volume.restrict (unitBox K)) :=
  (Classical.choose_spec (generatorTrace_spec K)).2.2.1

def classTheta (δ : ℝ) := generatorTrace K δ (unitHaar K)

theorem classTheta_nonneg (δ t : ℝ) : 0 ≤ classTheta K δ t := by
  unfold classTheta generatorTrace
  refine integral_nonneg fun y => ?_
  unfold orbitTrace
  refine tsum_nonneg fun I => tsum_nonneg fun n => ?_
  unfold orbitWeight
  positivity

theorem classTheta_measurable (δ : ℝ) : Measurable (classTheta K δ) := by
  have hs : Summable (fun I : Ideal (𝓞 K) =>
      logCell (nrRealPlaces K) (nrComplexPlaces K) δ (Ideal.absNorm I) 2) :=
    Complex.summable_ofReal.mp (log_cell_sum K _ _ δ le_rfl).summable
  have hh := hs.comp_injective
    (show Function.Injective (fun I : PositiveIdeal K => I.val) from Subtype.val_injective)
  letI : Countable (PositiveIdeal K) := Set.countable_univ_iff.mp
    (hh.countable_support.mono fun I _ =>
      log_cell_ne_zero (nrRealPlaces K) (nrComplexPlaces K) δ I.property le_rfl)
  let v := fun I : PositiveIdeal K => generatorVector I δ
  have hm : Measurable (fun p : ℝ × logSpace K => orbitTrace (Powers K) v (archChart K p)) := by
    unfold orbitTrace
    refine Measurable.tsum (fun I => Measurable.tsum (fun n => ?_))
    have hc : Continuous (fun p : ℝ × logSpace K => n +ᵥ archChart K p) :=
      continuous_const.add (archChart K).continuous
    unfold orbitWeight minkowskiSquare weightedLog
    fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := unitHaar K)).measurable

theorem classTheta_moment (F : DedekindContinuation K) (δ : ℝ) {x : ℝ} (hx : 2 ≤ x) :
    Integrable (fun t => classTheta K δ t * Real.exp (x * t)) ∧
      ((∫ t, classTheta K δ t * Real.exp (x * t) : ℝ) : ℂ) =
        dedekindMoment K (nrRealPlaces K) (nrComplexPlaces K) δ x :=
  integrable_of_cell_sum F _ _ δ hx _
    ((Classical.choose_spec (generatorTrace_spec K)).2.2.2 F δ x hx)

end IdealOrbit

open IdealOrbit

theorem E09_of_unit_reflection {m n : ℕ}
    (F : DedekindContinuation (KField m n)) (a : ℝ) (ha : 0 ≤ a)
    (he : ∀ t : ℝ, 0 < t →
      classTheta (KField m n) (logDiscK m n) (-t) =
        Real.exp t * classTheta (KField m n) (logDiscK m n) t + a * (Real.exp t - 1)) :
    E09_HadamardProduct F :=
  E09_of_theta (reflection_of_matching_moments (classTheta (KField m n) (logDiscK m n))
    (classTheta_measurable _ _) (classTheta_nonneg _ _) (fun _ hx => classTheta_moment _ F _ hx)
    ha he) F

end
end FrontierPrime.Expanded
