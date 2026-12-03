import FiniteFrontTransfer
import PriorityBase.AllDimensionalDomain
import PriorityBase.DimensionalAscent
import PriorityBase.DomainLocalization
import PriorityBase.ExpandingData
import PriorityBase.BoxActionScaling
import PriorityBase.AscentShear
import PriorityBase.TransverseResponse
import PriorityBase.CylinderNeighborhood

/-! The dimensional H0108 statement for the native unforced whole-space and
unit-torus predicates. Each direction keeps its own obstruction hypothesis. -/

namespace PriorityBase.DimensionalH0108
open ModifiedNSE AllDimensions

/-- At fixed dimension and viscosity, maximal-front existence suffices to
reduce the domain equivalence to its two independent physical transfers. -/
theorem nseAB_iff_two_obstruction_transfers {d : ℕ} {ν : ℝ}
    (wholeFront : ∀ a : Euclidean.Datum d, ∃ u p τ, Euclidean.MaximalFront ν a u p τ)
    (periodicFront : ∀ a : PeriodicDatum d, ∃ u p τ, Periodic.MaximalFront ν a.val u p τ) :
    (NSE_A d ν ↔ NSE_B d ν) ↔
      ((FiniteWholeSpaceFront d ν → FinitePeriodicFront d ν) ∧
       (FinitePeriodicFront d ν → FiniteWholeSpaceFront d ν)) :=
  (nse_equivalence_iff_finite_front_transfer wholeFront periodicFront).trans
    ⟨fun h => ⟨h.mp,h.mpr⟩,fun h => ⟨h.1,h.2⟩⟩

/-- To deduce periodic regularity from whole-space regularity it suffices to
construct fronts on the periodic side and transfer each finite obstruction. -/
theorem nseB_of_nseA {d : ℕ} {ν : ℝ}
    (periodicFront : ∀ a : PeriodicDatum d, ∃ u p τ, Periodic.MaximalFront ν a.val u p τ)
    (transfer : FinitePeriodicFront d ν → FiniteWholeSpaceFront d ν) (hA : NSE_A d ν) :
    NSE_B d ν := by
  by_contra hn
  obtain ⟨a,u,p,τ,front,hτ⟩ := transfer ((not_nseB_iff_finitePeriodicFront periodicFront).mp hn)
  exact hτ ((Euclidean.regular_iff_top front).mp (hA a))

/-- The opposite deduction only needs a front-existence family in whole space. -/
theorem nseA_of_nseB {d : ℕ} {ν : ℝ}
    (wholeFront : ∀ a : Euclidean.Datum d, ∃ u p τ, Euclidean.MaximalFront ν a u p τ)
    (transfer : FiniteWholeSpaceFront d ν → FinitePeriodicFront d ν) (hB : NSE_B d ν) :
    NSE_A d ν := by
  by_contra hn
  obtain ⟨a,u,p,τ,front,hτ⟩ := transfer ((not_nseA_iff_finiteWholeSpaceFront wholeFront).mp hn)
  exact hτ ((Periodic.regular_iff_lifetime_top front).mp (hB a))

/-- An actual periodic obstruction lifts through all higher dimensions. The
cylinder construction preserves the datum class and the finite lifetime. -/
theorem finitePeriodicFront_of_le {k d : ℕ} (hkd : k ≤ d) {ν : ℝ} (hν : 0 ≤ ν) :
    FinitePeriodicFront k ν → FinitePeriodicFront d ν := by
  induction hkd with
  | refl => exact id
  | step _ ih =>
    intro h
    obtain ⟨a,u,p,τ,front,hτ⟩ := ih h
    exact ⟨⟨_,PeriodicCylinder.admissible_lift a.property⟩,_,_,τ,
      PeriodicCylinder.maximalFront_lift hν front,hτ⟩

/-- A cross-domain implication at the higher dimension can be followed by
unconditional periodic descent at the original viscosity. -/
theorem nseA_implies_lower_nseB {k d : ℕ} (hkd : k ≤ d) {ν : ℝ} (hν : 0 ≤ ν)
    (transfer : NSE_A d ν → NSE_B d ν) : NSE_A d ν → NSE_B k ν :=
  fun h => PeriodicCylinder.nseB_of_le hkd hν (transfer h)

/-- A Euclidean Schwartz datum independent of the added coordinate vanishes.
Thus a nonzero periodic-style cylinder cannot realize the Euclidean transfer. -/
theorem schwartz_cylinder_eq_zero {d : ℕ} (a : Euclidean.Datum (d+1))
    (b : Euclidean.Space d → Euclidean.Space (d+1))
    (cylinder : ∀ x, a.value x = b (PeriodicCylinder.baseVector x)) : ∀ y, b y = 0 := by
  obtain ⟨C,hC,h⟩ := a.value.decay 1 0
  intro y
  by_contra hn
  have hn' := norm_pos_iff.mpr hn
  let R := C / ‖b y‖ + 1
  let x : Euclidean.Space (d+1) := WithLp.toLp 2 (Fin.cons R (fun i => y i))
  have hr : R ≤ ‖x‖ := (le_abs_self R).trans (PiLp.norm_apply_le x 0)
  have hc := h x
  rw [pow_one,norm_iteratedFDeriv_zero,cylinder x] at hc
  change ‖x‖ * ‖b y‖ ≤ C at hc
  have hR : R * ‖b y‖ ≤ C := (mul_le_mul_of_nonneg_right hr hn'.le).trans hc
  dsimp only [R] at hR
  rw [add_mul,div_mul_cancel₀ _ hn'.ne',one_mul] at hR
  linarith

end PriorityBase.DimensionalH0108
