import FRONTIER_PRIME.Euler.PointTrace
import FRONTIER_PRIME.Euler.ClassAverage

/-! No zeta identity is required of the field lattices. It suffices to
construct frames for the inverse ideal classes and identify their duals. -/
namespace FrontierPrime.Expanded
open MeasureTheory NumberField TheEndOfRH IdealOrbit
open NumberField.Units.dirichletUnitTheorem
attribute [local instance] kFieldNumberField
set_option autoImplicit false
noncomputable section

variable {J d : Type} [Fintype J] [Fintype d] [Nonempty d]

def IdealFrameData (K : Type) [Field K] [NumberField K] (δ : ℝ)
    (A : J → logSpace K → LatticeFrame d) (e : J × NZ d ≃ Point K)
    (P : J ≃ J) (b : J → logSpace K) : Prop :=
  (∀ t y j n, minkowskiSquare (archChart K (t,y) + pointVector K δ (e (j,n))) =
      ‖scaleFrame (A j y) t (fun i => (n.val i : ℝ))‖^2) ∧
  (∀ t j, Integrable (fun y => latticeTheta (scaleFrame (A j y) t)) (unitHaar K)) ∧
  (∀ t j (g : NumberField.Units.unitLattice K) y,
      latticeTheta (scaleFrame (A j (g +ᵥ y)) t) = latticeTheta (scaleFrame (A j y) t)) ∧
  (∀ j y, ∃ B : LatticeFrame d, LatticePair (A j y) B 1 ∧
    ∀ t, latticeTheta (scaleFrame B t) = latticeTheta (scaleFrame (A (P j) (b j - y)) t))

theorem classTheta_reflection (K : Type) [Field K] [NumberField K] (δ : ℝ)
    (A : J → logSpace K → LatticeFrame d) (e : J × NZ d ≃ Point K)
    (P : J ≃ J) (b : J → logSpace K) (h : IdealFrameData K δ A e P b) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ t : ℝ, 0 < t →
      classTheta K δ (-t) = Real.exp t * classTheta K δ t + c * (Real.exp t - 1) := by
  obtain ⟨hv,hi,hp,hd⟩ := h
  have hS : IsAddFundamentalDomain (NumberField.Units.unitLattice K) (unitBox K) volume :=
    ZLattice.isAddFundamentalDomain (NumberField.Units.basisUnitLattice K) volume
  refine class_average_reflection hS (unitHaar K) (unitHaar_restrict K)
    (fun t j y => latticeTheta (scaleFrame (A j y) t)) P b hi hp ?_
    (classWeight_pos K).le (classTheta K δ) (classTheta_eq_frames K δ A e hv)
  intro t _ j y
  obtain ⟨B,hB,he⟩ := hd j y
  rw [← he t]
  exact gaussian_poisson _ _ (Real.exp_pos t) (scale_pair hB t)

theorem E09_of_ideal_frames {m n : ℕ}
    (A : J → logSpace (KField m n) → LatticeFrame d)
    (e : J × NZ d ≃ Point (KField m n))
    (P : J ≃ J) (b : J → logSpace (KField m n))
    (h : IdealFrameData (KField m n) (logDiscK m n) A e P b)
    (F : DedekindContinuation (KField m n)) : E09_HadamardProduct F := by
  obtain ⟨c,hc,he⟩ := classTheta_reflection _ _ A e P b h
  exact E09_of_unit_reflection F c hc he

end
end FrontierPrime.Expanded
