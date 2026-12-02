import Spine.Bridges.StokesDuhamel

namespace AttackOnStokes.Bridges.StokesCausality
open MeasureTheory Set FourierTrace StokesSpectrum
open scoped ENNReal Interval

noncomputable section
variable {d : ℕ} {α : Type*} [MeasurableSpace α] (M : Model d α)

theorem injective_embedding : Function.Injective (J M) := by
  intro u v he
  apply Subtype.ext; apply Lp.ext
  filter_upwards [multiplier_ae M (lower M) u,multiplier_ae M (lower M) v] with ξ hu hv
  have E := congrArg (fun z : H M => z.1 ξ) he
  change (J M u).1 ξ = (J M v).1 ξ at E
  rw [hu,hv] at E
  exact (smul_right_injective (M:=Velocity d) (by exact inv_ne_zero (Real.sqrt_pos.mpr (zero_lt_one.trans_le (M.one_le ξ))).ne' : (lower M).g ξ ≠ 0)) E

private theorem equal_history (b : Bool) {T t ν r : ℝ} (hT : 0 < T) (hν : 0 < ν)
    (u v : StokesGraph.trajectories (J M) T) (initial : u.1.1 = v.1.1)
    (force : ((graphEquiv M b hT hν u).2 : ℝ → H M) =ᵐ[volume.restrict (Icc 0 t)] (graphEquiv M b hT hν v).2)
    (hr : r ∈ Icc 0 t) (ht : t ≤ T) :
    StokesEvaluation.trace (scale M) hT u r = StokesEvaluation.trace (scale M) hT v r := by
  let f := (graphEquiv M b hT hν u).2
  let g := (graphEquiv M b hT hν v).2
  have I : (∫ x in 0..r, StokesHeat.heat M b (ν*(r-x)) (f x)) =
      ∫ x in 0..r, StokesHeat.heat M b (ν*(r-x)) (g x) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_imp_of_ae_restrict force] with x hx hmem
    exact congrArg (StokesHeat.heat M b (ν*(r-x))) (hx ⟨((uIoc_of_le hr.1) ▸ hmem).1.le,((uIoc_of_le hr.1) ▸ hmem).2.trans hr.2⟩)
  have hrT : r ∈ Icc 0 T := ⟨hr.1,hr.2.trans ht⟩
  have ha := congrArg (fun x : H M => StokesHeat.heat M b (ν*r) (J M x)) initial
  exact injective_embedding M ((StokesDuhamel.native M b hT hν u hrT).trans
    ((congrArg₂ (·+·) ha I).trans (StokesDuhamel.native M b hT hν v hrT).symm))

/-- Prefix-locality of the high-order physical trajectory follows directly
from the heat Duhamel formula for its continuous trace. -/
theorem prefix_uniqueness (b : Bool) {T t ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (ht : t ≤ T)
    (u v : StokesGraph.trajectories (J M) T) (initial : u.1.1 = v.1.1)
    (force : ((graphEquiv M b hT hν u).2 : ℝ → H M) =ᵐ[volume.restrict (Icc 0 t)] (graphEquiv M b hT hν v).2) :
    (u.1.2.1 : ℝ → H M) =ᵐ[volume.restrict (Icc 0 t)] v.1.2.1 := by
  have leμ := ae_mono (volume.restrict_mono_set (show Icc 0 t ⊆ Icc 0 T from Icc_subset_Icc_right ht))
  filter_upwards [(StokesEvaluation.trace_ae (scale M) hT u).filter_mono leμ,
    (StokesEvaluation.trace_ae (scale M) hT v).filter_mono leμ,ae_restrict_mem measurableSet_Icc] with r hu hv hr
  exact injective_embedding M (hu.symm.trans ((equal_history M b hT hν u v initial force hr ht).trans hv))

#print axioms prefix_uniqueness
end
end AttackOnStokes.Bridges.StokesCausality
