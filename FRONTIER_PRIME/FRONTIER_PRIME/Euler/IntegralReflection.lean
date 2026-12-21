import FRONTIER_PRIME.Euler.FrameVolume
import FRONTIER_PRIME.Euler.IntegralImage

/-! No change of integral basis is needed. It suffices to realize the
lengths of each paired lattice by distinct vectors with integral pairings. -/
namespace FrontierPrime.Expanded
open MeasureTheory NumberField TheEndOfRH
open NumberField.Units.dirichletUnitTheorem
attribute [local instance] kFieldNumberField
set_option autoImplicit false
noncomputable section

namespace IdealOrbit

variable (K : Type) [Field K] [NumberField K]

abbrev canonicalFrame := normalizedFrame K (fieldDelta K)

def IntegralPairs : Prop :=
  ∀ C y, let A := canonicalFrame K C y
         let M := canonicalFrame K (dualClass K C) (dualShift K C - y)
         IntegralImage A M ∧ IntegralImage M A

theorem reflection_of_integral_pairs (h : IntegralPairs K) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ t : ℝ, 0 < t →
      classTheta K (fieldDelta K) (-t) =
        Real.exp t * classTheta K (fieldDelta K) t + c * (Real.exp t - 1) := by
  letI : Nonempty (Coord K) := Fintype.card_pos_iff.mp
    (by rw [card_coord]; exact Module.finrank_pos)
  have hS : IsAddFundamentalDomain (NumberField.Units.unitLattice K) (unitBox K) volume :=
    ZLattice.isAddFundamentalDomain (NumberField.Units.basisUnitLattice K) volume
  have hv := lengths_of_base K (fieldDelta K) _ (normalizedFrame_lengths K _)
  refine class_average_reflection hS (unitHaar K) (unitHaar_restrict K)
    (fun t C y => latticeTheta (scaleFrame (canonicalFrame K C y) t)) (dualClass K)
    (dualShift K) (lengths_integrable K _ _ hv) (lengths_periodic K _ _ hv) ?_
    (classWeight_pos K).le (classTheta K (fieldDelta K))
    (classTheta_eq_frames K _ (canonicalFrame K) (classPointEquiv K) hv)
  intro t _ C y
  exact integral_image_reflection (normalizedFrame_preserving K C y)
    (normalizedFrame_preserving K _ _) (h C y).1 (h C y).2 t

end IdealOrbit

open IdealOrbit

theorem E09_of_integral_pairs {m n : ℕ} (h : IntegralPairs (KField m n))
    (F : DedekindContinuation (KField m n)) : E09_HadamardProduct F := by
  obtain ⟨c,hc,he⟩ := reflection_of_integral_pairs _ h
  exact E09_of_unit_reflection F c hc he

end
end FrontierPrime.Expanded
