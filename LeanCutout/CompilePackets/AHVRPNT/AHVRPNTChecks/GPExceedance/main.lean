import AHVRPNTChecks.GPExceedance.Spine.Readout
import AHVRPNTChecks.GPExceedance.Spine.Transfer
import AHVRPNTChecks.GPExceedance.Spine.Measure

/-! Prime exceedance and the classical Riemann hypothesis. The vanishing estimate is an explicit premise in the final implication. -/

set_option autoImplicit false
noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace AHVR.PrimeReconstruction.GPExceedance

/-- Unconditional spatial limit. The union counts overlap only once. -/
theorem GP_EXCEEDANCE_LIMIT :
    Tendsto L atTop (𝓝 (mass shadow)) :=
  mass_limit measurableSet_exceed shadow_open agreement_ae

theorem GP_EXCEEDANCE_INTERVALS :
    Tendsto L atTop (𝓝 (mass
      (⋃ z ∈ rightZeros, Set.Ioo (z.im - intervalRadius z) (z.im + intervalRadius z)))) := by
  rw [← shadow_as_intervals]
  exact GP_EXCEEDANCE_LIMIT

/-- Only the finite prime sum and continuum subtraction occur in L.
The index k starts at zero and represents order r = k+1. -/
theorem GP_EXCEEDANCE_RH_IFF :
    _root_.RiemannHypothesis ↔ Tendsto L atTop (𝓝 0) := by
  have he : mass shadow = 0 ↔ _root_.RiemannHypothesis :=
    (mass_zero_iff shadow_open).trans shadow_empty_iff
  constructor
  · intro h
    rw [← he.mpr h]
    exact GP_EXCEEDANCE_LIMIT
  · intro h
    exact he.mp (tendsto_nhds_unique GP_EXCEEDANCE_LIMIT h)

/-- No rate or uniform estimate in t is required. -/
theorem GP_EXCEEDANCE_SUBSEQ_IFF :
    _root_.RiemannHypothesis ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => L (φ n)) atTop (𝓝 0) := by
  constructor
  · exact fun h => ⟨id, strictMono_id, GP_EXCEEDANCE_RH_IFF.mp h⟩
  · rintro ⟨φ, hφ, h⟩
    have hz : mass shadow = 0 :=
      tendsto_nhds_unique (GP_EXCEEDANCE_LIMIT.comp hφ.tendsto_atTop) h
    exact shadow_empty_iff.mp ((mass_zero_iff shadow_open).mp hz)

/-- Open arithmetic endpoint. No witness is introduced in this packet. -/
def PrimeExceedanceVanishes : Prop := Tendsto L atTop (𝓝 0)

theorem RH_of_prime_exceedance (h : PrimeExceedanceVanishes) : _root_.RiemannHypothesis :=
  GP_EXCEEDANCE_RH_IFF.mpr h

end AHVR.PrimeReconstruction.GPExceedance
