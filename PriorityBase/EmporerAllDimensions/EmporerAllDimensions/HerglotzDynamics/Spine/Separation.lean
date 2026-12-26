import EmporerAllDimensions.HerglotzDynamics.Spine.Time
import EmporerAllDimensions.HerglotzDynamics.Spine.Actions
import EmporerAllDimensions.HerglotzDynamics.Spine.Readout
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Rat.Cast.Order

/-! The same signal system at every nonnegative rational time has one
discrete representation. Even interpolation on its image is impossible
if the interpolating family must be jointly continuous on all of K. -/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.HerglotzDynamics

open Topology
open scoped NNRat

abbrev Clock := Multiplicative ℚ≥0

def timeOf (g : Clock) : ℝ := ((g.toAdd : ℚ) : ℝ)

theorem timeOf_nonneg (g : Clock) : 0 ≤ timeOf g :=
  Rat.cast_nonneg.mpr (NNRat.coe_nonneg _)

theorem timeOf_one : timeOf 1 = 0 := by
  change ((0 : ℚ) : ℝ) = 0
  exact Rat.cast_zero

theorem timeOf_mul (g h : Clock) : timeOf (g * h) = timeOf g + timeOf h := by
  simp only [timeOf, toAdd_mul, NNRat.coe_add, Rat.cast_add]

/-- A single embedding of the signal space handles all rational times. -/
theorem rational_slide :
    ∃ (S : Clock → Model → Model) (e : Signal → Model),
      (∀ g, Continuous (S g)) ∧ (∀ F, S 1 F = F) ∧
      (∀ g h F, S (g*h) F = S g (S h F)) ∧ IsEmbedding e ∧
      ∀ g f, S g (e f) = e (slide (timeOf g) f) := by
  have hinj : Function.Injective (fun g : Clock => (g.toAdd : ℚ)) :=
    fun _ _ he => Multiplicative.toAdd.injective (NNRat.coe_injective he)
  have : Countable Clock := hinj.countable
  obtain ⟨S, hc, h1, hm, hu⟩ := countable_actions Clock
  have ht (g : Clock) : Continuous (slide (timeOf g)) :=
    slide_continuous.comp (continuous_const.prodMk continuous_id)
  have hz (f : Signal) : slide (timeOf 1) f = f := by rw [timeOf_one, slide_zero]
  have ha (g h : Clock) (f : Signal) :
      slide (timeOf (g*h)) f = slide (timeOf g) (slide (timeOf h) f) := by
    rw [timeOf_mul, slide_add (timeOf_nonneg g) (timeOf_nonneg h)]
  obtain ⟨e, he, heq⟩ := hu Signal (fun g => slide (timeOf g)) ht hz ha
  exact ⟨S, e, hc, h1, hm, he, heq⟩

/-- Only the values on the represented image at rational times are
prescribed. Even the semigroup law is unnecessary for this obstruction. -/
theorem no_rational_interpolation {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {R : ℝ → Y → Y} (hc : Continuous (fun p : ℝ × Y => R p.1 p.2))
    (hid : ∀ y, R 0 y = y) {e : Signal → Y} (he : IsEmbedding e) :
    ¬ ∀ g : Clock, ∀ f, R (timeOf g) (e f) = e (slide (timeOf g) f) := by
  intro hi
  apply no_compact_slide hc hid he
  intro t ht f
  have hL : Continuous (fun s : ℝ => R s (e f)) :=
    hc.comp (continuous_id.prodMk continuous_const)
  have hR : Continuous (fun s : ℝ => e (slide s f)) :=
    he.continuous.comp (slide_continuous.comp (continuous_id.prodMk continuous_const))
  by_contra hn
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp (isOpen_ne_fun hL hR) t hn
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show t < t + δ from lt_add_of_pos_right _ hδ)
  have hq0 : 0 ≤ q := Rat.cast_nonneg.mp (ht.trans hq.le)
  have hball : (q : ℝ) ∈ Metric.ball t δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hq)]
    linarith
  exact (hsub hball) (hi (Multiplicative.ofAdd (⟨q,hq0⟩ : ℚ≥0)) f)

/-- A compact family of strict Herglotz functions with a rational-time
action that has no jointly continuous real-time interpolation. -/
theorem EMPORER_TIME_SEPARATION :
    IsCompact (Set.range cubeMap) ∧ (∀ A : Model, IsProfile A.val) ∧
    ∃ (S : Clock → Model → Model) (e : Signal → Model),
      (∀ g, Continuous (S g)) ∧ (∀ F, S 1 F = F) ∧
      (∀ g h F, S (g*h) F = S g (S h F)) ∧ IsEmbedding e ∧
      (∀ g f, S g (e f) = e (slide (timeOf g) f)) ∧
      ¬ ∃ R : ℝ → Model → Model, Continuous (fun p : ℝ × Model => R p.1 p.2) ∧
        (∀ y, R 0 y = y) ∧ ∀ g f, R (timeOf g) (e f) = S g (e f) := by
  have : CompactSpace Model := isCompact_iff_compactSpace.mp model_compact
  obtain ⟨S, e, hc, h1, hm, he, heq⟩ := rational_slide
  refine ⟨model_compact, model_strict, S, e, hc, h1, hm, he, heq, ?_⟩
  rintro ⟨R, hR, h0, hr⟩
  exact no_rational_interpolation hR h0 he (fun g f => (hr g f).trans (heq g f))

#print axioms EMPORER_TIME_SEPARATION
#print axioms EMPORER_HERGLOTZ_DYNAMICS
#print axioms countable_actions
#print axioms no_rational_interpolation
#print axioms finite_samples_no_decoder
#print axioms no_continuous_total_mass

end EmporerAllDimensions.HerglotzDynamics
end
