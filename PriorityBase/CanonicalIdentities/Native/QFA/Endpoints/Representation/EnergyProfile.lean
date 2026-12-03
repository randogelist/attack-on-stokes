import QFA.Endpoints.Representation.FiniteEnergy
import QFA.Endpoints.Energy.ProductBudget
import QFA.Endpoints.GoodTime.Cutoff
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! Full-volume spatial L² energy of a real vector field and the three
directional gradient fields on a positive time interval. -/

set_option autoImplicit false
set_option Elab.async true

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators Interval

namespace QFA.Representation

/-- Real three-vector L2 fields on R3 with full Lebesgue volume.
Neither the spatial domain nor the measure is periodic or restricted. -/
abbrev RealSpatialL2 :=
  Lp (EuclideanSpace ℝ (Fin 3)) 2
    (volume : Measure (EuclideanSpace ℝ (Fin 3)))

/-- Squared spatial L2 norm of the velocity field. -/
def velocityEnergy (v : RealSpatialL2) : ℝ := ‖v‖ ^ 2

/-- Sum of the three directional L2 energies. For actual weak-gradient
witnesses, this is the Frobenius gradient energy, not an operator norm. -/
def gradientEnergy (G : Fin 3 → RealSpatialL2) : ℝ :=
  ∑ j : Fin 3, ‖G j‖ ^ 2

theorem velocityEnergy_nonneg (v : RealSpatialL2) :
    0 ≤ velocityEnergy v := by
  exact sq_nonneg _

theorem gradientEnergy_nonneg (G : Fin 3 → RealSpatialL2) :
    0 ≤ gradientEnergy G := by
  rw [gradientEnergy, Fin.sum_univ_def]
  exact FiniteEnergy.sum_closed (fun x : ℝ => 0 ≤ x) le_rfl (fun _ _ => add_nonneg)
    (fun j => ‖G j‖ ^ 2) (List.finRange 3) (fun _ _ => sq_nonneg _)

/-- D02.05: precise field-level data needed for the scalar energy argument.

Time integrability is specified on each finite positive interval. The
zero-start energy inequality is required at every nonnegative upper endpoint.
The structure is an energy-data predicate, not a definition of PDE admissibility.
-/
structure EnergyProfile
    (ν : ℝ) (a : RealSpatialL2)
    (u : ℝ → RealSpatialL2) (G : ℝ → Fin 3 → RealSpatialL2) : Prop where
  velocity_aestronglyMeasurable :
    ∀ R : ℝ, 0 < R →
      AEStronglyMeasurable u (volume.restrict (Ioo (0 : ℝ) R))
  gradient_memLp :
    ∀ R : ℝ, 0 < R → ∀ j : Fin 3,
      MemLp (fun t => G t j) 2 (volume.restrict (Ioo (0 : ℝ) R))
  zero_start_energy :
    ∀ t : ℝ, 0 ≤ t →
      velocityEnergy (u t) +
          2 * ν * (∫ r in (0 : ℝ)..t, gradientEnergy (G r)) ≤
        velocityEnergy a

theorem EnergyProfile.velocityEnergy_aestronglyMeasurable
    {ν R : ℝ} {a : RealSpatialL2}
    {u : ℝ → RealSpatialL2} {G : ℝ → Fin 3 → RealSpatialL2}
    (h : EnergyProfile ν a u G) (hR : 0 < R) :
    AEStronglyMeasurable (fun t => velocityEnergy (u t))
      (volume.restrict (Ioo (0 : ℝ) R)) := by
  exact (h.velocity_aestronglyMeasurable R hR).norm.pow 2

theorem EnergyProfile.gradientEnergy_integrable
    {ν R : ℝ} {a : RealSpatialL2}
    {u : ℝ → RealSpatialL2} {G : ℝ → Fin 3 → RealSpatialL2}
    (h : EnergyProfile ν a u G) (hR : 0 < R) :
    Integrable (fun t => gradientEnergy (G t))
      (volume.restrict (Ioo (0 : ℝ) R)) := by
  let term (j : Fin 3) (t : ℝ) := ‖G t j‖ ^ 2
  have as_sum : (fun t => gradientEnergy (G t)) = ∑ j : Fin 3, term j := by
    funext t
    simp only [gradientEnergy, Finset.sum_apply, term]
  rw [as_sum, Fin.sum_univ_def]
  exact FiniteEnergy.sum_closed (fun f => Integrable f (volume.restrict (Ioo (0 : ℝ) R)))
    (integrable_zero _ _ _) (fun _ _ hf hg => hf.add hg) term (List.finRange 3)
    (fun j _ => (h.gradient_memLp R hR j).integrable_norm_pow (p := 2) (by decide))

theorem EnergyProfile.gradientEnergy_intervalIntegrable
    {ν R : ℝ} {a : RealSpatialL2}
    {u : ℝ → RealSpatialL2} {G : ℝ → Fin 3 → RealSpatialL2}
    (h : EnergyProfile ν a u G) (hR : 0 < R) :
    IntervalIntegrable (fun t => gradientEnergy (G t)) volume (0 : ℝ) R := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr
  change Integrable _ (volume.restrict (Ioc (0 : ℝ) R))
  rw [← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
  exact h.gradientEnergy_integrable hR

theorem EnergyProfile.velocityEnergy_le_envelope
    {ν : ℝ} {a : RealSpatialL2}
    {u : ℝ → RealSpatialL2} {G : ℝ → Fin 3 → RealSpatialL2}
    (h : EnergyProfile ν a u G) {t : ℝ} (ht : 0 ≤ t) :
    velocityEnergy (u t) ≤
      QFA.Energy.envelope ‖a‖ ν (fun r => gradientEnergy (G r)) t := by
  exact le_sub_iff_add_le.mpr (h.zero_start_energy t ht)

theorem EnergyProfile.velocityEnergy_le_envelope_ae
    {ν R : ℝ} {a : RealSpatialL2}
    {u : ℝ → RealSpatialL2} {G : ℝ → Fin 3 → RealSpatialL2}
    (h : EnergyProfile ν a u G) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) R),
      velocityEnergy (u t) ≤
        QFA.Energy.envelope ‖a‖ ν (fun r => gradientEnergy (G r)) t := by
  exact (ae_restrict_mem measurableSet_Ioo).mono fun _ ht => h.velocityEnergy_le_envelope ht.1.le

theorem EnergyProfile.energy_product_budget_Ioo
    {ν R : ℝ} {a : RealSpatialL2}
    {u : ℝ → RealSpatialL2} {G : ℝ → Fin 3 → RealSpatialL2}
    (h : EnergyProfile ν a u G) (hν : 0 < ν) (hR : 0 < R) :
    Integrable (fun t => velocityEnergy (u t) * gradientEnergy (G t))
        (volume.restrict (Ioo (0 : ℝ) R)) ∧
      (∫ t in Ioo (0 : ℝ) R, velocityEnergy (u t) * gradientEnergy (G t)) ≤
        ‖a‖ ^ 4 / (4 * ν) := by
  exact QFA.Energy.product_budget_Ioo hR.le hν (h.gradientEnergy_intervalIntegrable hR)
    (h.velocityEnergy_aestronglyMeasurable hR)
    (.of_forall fun t => gradientEnergy_nonneg (G t))
    (.of_forall fun t => velocityEnergy_nonneg (u t))
    (h.velocityEnergy_le_envelope_ae (R := R))

theorem EnergyProfile.exists_subcritical_good_time
    {ν δ : ℝ} {a : RealSpatialL2}
    {u : ℝ → RealSpatialL2} {G : ℝ → Fin 3 → RealSpatialL2}
    {Good : ℝ → Prop}
    (h : EnergyProfile ν a u G) (hν : 0 < ν)
    (hcut : ‖a‖ ^ 4 / (16 * Real.pi ^ 2 * ν ^ 5) < δ)
    (hgood : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) δ), Good t) :
    ∃ s, 0 < s ∧ s < δ ∧ Good s ∧
      velocityEnergy (u s) * gradientEnergy (G s) < 4 * Real.pi ^ 2 * ν ^ 4 := by
  have positive := (QFA.Endpoints.GoodTime.qfa_cutoff_nonneg ‖a‖ hν).trans_lt hcut
  obtain ⟨integrable, budget⟩ := h.energy_product_budget_Ioo hν positive
  exact QFA.Endpoints.GoodTime.exists_subcritical_product_good_time hν hcut integrable hgood budget

end QFA.Representation
