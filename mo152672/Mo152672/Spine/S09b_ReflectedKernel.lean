import Mo152672.Spine.S09a_DirectFoldConvolution
import Mathlib.Topology.MetricSpace.Thickening

/-! Reflection and sign transport through the exact ordered partial fold,
and compact buffers for the normalized bump's weak test. -/
namespace OMA.S_mo_152672.Spine
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ContDiff BigOperators

variable {d : ℕ}

theorem mo_partialDeriv_reflect_scaled (i : Fin d) (c : ℝ)
    (ρ : Euc d → ℝ) (hs : ContDiff ℝ ∞ ρ) (x : Euc d) :
    partialDeriv i (fun z => c * ρ (x-z)) =
      fun z => (-c) * partialDeriv i ρ (x-z) := by
  funext z
  have hsub : HasFDerivAt (fun t : Euc d => x-t)
      (-(ContinuousLinearMap.id ℝ (Euc d))) z :=
    (hasFDerivAt_id (𝕜 := ℝ) z).const_sub x
  have hd : HasFDerivAt (fun y : Euc d => c * ρ (x-y))
      (c • (fderiv ℝ ρ (x-z)).comp (-(ContinuousLinearMap.id ℝ (Euc d)))) z :=
    ((hs.differentiable (by simp) (x-z)).hasFDerivAt.comp z hsub).const_mul c
  unfold partialDeriv
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.id_apply, map_neg, smul_eq_mul]
  <;> ring

theorem mo_iterate_reflect_scaled (i : Fin d) (m : ℕ) (c : ℝ)
    (ρ : Euc d → ℝ) (hs : ContDiff ℝ ∞ ρ) (x : Euc d) :
    ContDiff ℝ ∞ ((partialDeriv i)^[m] ρ) ∧
      (partialDeriv i)^[m] (fun z => c * ρ (x-z)) =
      fun z => (c * (-1 : ℝ)^m) * ((partialDeriv i)^[m] ρ) (x-z) := by
  induction m with
  | zero => exact ⟨hs, by simp⟩
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    refine ⟨mo_partialDeriv_smooth i ih.1, ?_⟩
    rw [ih.2, mo_partialDeriv_reflect_scaled i _ _ ih.1 x]
    funext z
    rw [pow_succ]
    ring

theorem mo_fold_reflect_scaled (is : List (Fin d)) (α : Fin d → ℕ)
    (c : ℝ) (ρ : Euc d → ℝ) (hs : ContDiff ℝ ∞ ρ) (x : Euc d) :
    ContDiff ℝ ∞ (partialFold is α ρ) ∧
      partialFold is α (fun z => c * ρ (x-z)) =
      fun z => (c * (-1 : ℝ)^((is.map α).sum)) * partialFold is α ρ (x-z) := by
  induction is with
  | nil => exact ⟨hs, by simp [partialFold]⟩
  | cons i is ih =>
    obtain ⟨hsm,heq⟩ := ih
    obtain ⟨hsm',heq'⟩ := mo_iterate_reflect_scaled i (α i)
      (c * (-1 : ℝ)^((is.map α).sum)) (partialFold is α ρ) hsm x
    refine ⟨hsm', ?_⟩
    change (partialDeriv i)^[α i] (partialFold is α (fun z => c * ρ (x-z))) =
      fun z => (c * (-1 : ℝ)^(((i :: is).map α).sum)) *
        ((partialDeriv i)^[α i] (partialFold is α ρ)) (x-z)
    rw [heq, heq']
    funext z
    simp only [List.map_cons, List.sum_cons, pow_add]
    ring

theorem mo_partialIter_reflect (α : Fin d → ℕ)
    (ρ : Euc d → ℝ) (hs : ContDiff ℝ ∞ ρ) (x : Euc d) :
    partialIter α (fun z => ρ (x-z)) =
      fun z => (-1 : ℝ)^(∑ i : Fin d, α i) * partialIter α ρ (x-z) := by
  have hsum : ((List.finRange d).map α).sum = ∑ i : Fin d, α i := by
    rw [← List.ofFn_eq_map, List.sum_ofFn]
  simpa only [one_mul, hsum, partialIter_eq_partialFold] using
    (mo_fold_reflect_scaled (List.finRange d) α 1 ρ hs x).2

theorem mo_reflected_bump_support (n : ℕ) (x : Euc d) :
    tsupport (fun z => (sobolevBump (d := d) n).normed volume (x-z)) ⊆
      Metric.closedBall x (sobolevBump (d := d) n).rOut := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro z hz
  have hm : x-z ∈ Function.support ((sobolevBump (d := d) n).normed volume) := hz
  rw [(sobolevBump (d := d) n).support_normed_eq (μ := volume)] at hm
  change dist (x-z) 0 < _ at hm
  rw [dist_zero_right] at hm
  change dist z x ≤ _
  rw [dist_comm, dist_eq_norm]
  exact hm.le

theorem mo_reflected_bump_buffer {V : Set (Euc d)} {δ : ℝ}
    (n : ℕ) {x : Euc d} (hx : x ∈ V)
    (hr : (sobolevBump (d := d) n).rOut ≤ δ) :
    tsupport (fun z => (sobolevBump (d := d) n).normed volume (x-z)) ⊆
      Metric.cthickening δ V := by
  intro z hz
  have hb := mo_reflected_bump_support n x hz
  exact Metric.mem_cthickening_of_dist_le z x δ V hx (hb.trans hr)

theorem mo_compact_buffer {V Ω : Set (Euc d)}
    (hV : IsCompact V) (hΩ : IsOpen Ω) (hsub : V ⊆ Ω) :
    ∃ δ > 0, IsCompact (Metric.cthickening δ V) ∧
      Metric.cthickening δ V ⊆ Ω ∧ V ⊆ Metric.cthickening δ V := by
  obtain ⟨δ,hδ,hK⟩ := hV.exists_cthickening_subset_open hΩ hsub
  exact ⟨δ,hδ,hV.cthickening,hK,Metric.self_subset_cthickening _⟩

#print axioms mo_partialIter_reflect
#print axioms mo_reflected_bump_buffer
#print axioms mo_compact_buffer
end OMA.S_mo_152672.Spine
