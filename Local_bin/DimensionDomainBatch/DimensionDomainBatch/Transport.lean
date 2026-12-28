import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Energy of transverse lifts at one fixed time. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DimensionDomainBatch.Transport

/-- An unchanged base energy density contributes once per unit of transverse volume. -/
theorem constant_lift_energy {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite ν]
    {e : X → ℝ≥0∞} (he : AEMeasurable e μ) :
    ∫⁻ z, e z.1 ∂(μ.prod ν) = (∫⁻ x, e x ∂μ) * ν univ := by
  simpa using
    (lintegral_prod_mul (μ := μ) (ν := ν) (g := fun _ : Y => (1 : ℝ≥0∞))
      he aemeasurable_const)

/-- Finite total mass bounds the sum over every finite family of disjoint cells. -/
theorem disjoint_cell_masses_summable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {cells : ℕ → Set X}
    (hm : ∀ n, MeasurableSet (cells n))
    (hd : Pairwise fun i j => Disjoint (cells i) (cells j)) :
    Summable fun n => μ.real (cells n) := by
  apply summable_of_sum_range_le (c := μ.real univ) (fun _ => ENNReal.toReal_nonneg)
  intro n
  change ∑ i ∈ Finset.range n, μ.real (cells i) ≤ μ.real univ
  rw [← measureReal_biUnion_finset (μ := μ) (s := Finset.range n)
    (fun i _ j _ hij => hd hij) (fun i _ => hm i)]
  exact measureReal_mono (subset_univ _)

/-- Finite energy forces the energy of disjoint transverse cells to tend to zero.
The cell energies may vary and the cells need not cover the target space. -/
theorem disjoint_cell_energy_tends_to_zero {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {e : X → ℝ≥0∞} (hfinite : (∫⁻ x, e x ∂μ) ≠ ⊤)
    {cells : ℕ → Set X} (hm : ∀ n, MeasurableSet (cells n))
    (hd : Pairwise fun i j => Disjoint (cells i) (cells j)) :
    Tendsto (fun n => (∫⁻ x in cells n, e x ∂μ).toReal) atTop (𝓝 0) := by
  let : IsFiniteMeasure (μ.withDensity e) := isFiniteMeasure_withDensity hfinite
  have h := (disjoint_cell_masses_summable (μ.withDensity e) hm hd).tendsto_atTop_zero
  simpa only [measureReal_def, withDensity_apply _ (hm _)] using h

/-- A fixed positive cell-energy floor occurring arbitrarily far along a disjoint
sequence obstructs finite whole-space energy, even if the lift changes between cells. -/
theorem infinite_energy_of_recurrent_cell_floor {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {e : X → ℝ≥0∞} {cells : ℕ → Set X}
    (hm : ∀ n, MeasurableSet (cells n))
    (hd : Pairwise fun i j => Disjoint (cells i) (cells j))
    {ε : ℝ} (hε : 0 < ε)
    (hfloor : ∀ N : ℕ, ∃ n ≥ N, ENNReal.ofReal ε ≤ ∫⁻ x in cells n, e x ∂μ) :
    (∫⁻ x, e x ∂μ) = ⊤ := by
  by_contra hfinite
  have hlim := disjoint_cell_energy_tends_to_zero μ hfinite hm hd
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually_lt_const hε)
  obtain ⟨n, hn, hcell⟩ := hfloor N
  have hcellfinite := ne_top_of_le_ne_top hfinite (setLIntegral_le_lintegral (μ := μ) (cells n) e)
  have hreal := ENNReal.toReal_mono hcellfinite hcell
  rw [ENNReal.toReal_ofReal hε.le] at hreal
  exact (not_le_of_gt (hN n hn)) hreal

end DimensionDomainBatch.Transport
