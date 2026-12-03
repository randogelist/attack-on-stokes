import Spine.Bridges.CriticalRestartRestriction
import Spine.Bridges.CriticalSmoothingTrace

namespace AttackOnStokes.Bridges.CriticalInteriorOrders

open MeasureTheory Set FourierTrace StokesSpectrum CriticalEndpoint CriticalMetric
open CriticalSmoothingTrace CriticalRestartRestriction
open scoped ENNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {M : Model d Ω}

def highMoment (W : Radius M) (j : ℕ) (u : H M) : Prop :=
  MemLp (fun ξ => W.ρ ξ ^ j • modes u ξ) 2 M.μ

private theorem interior {T δ : ℝ} (hδ : 0 < δ) (le : δ ≤ T) {P : ℝ → Prop}
    (h : ∀ᵐ t ∂volume.restrict (Icc 0 T), P t) : ∃ t ∈ Ioo 0 δ, P t := by
  apply Measure.exists_mem_of_measure_ne_zero_of_ae (μ := volume)
  · rw [Real.volume_Ioo, sub_zero]; exact (ENNReal.ofReal_pos.mpr hδ).ne'
  · exact ae_mono (Measure.restrict_mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right le)) le_rfl) h

/-- Iterate the actual one-order graph gains within one fixed physical
solution. For every order and every positive delay there is an earlier
restart datum of that order on the original clock. -/
theorem good_slices (W : Radius M) (b : Bool) (B : H M →L[ℝ] H M →L[ℝ] H M)
    {ν L : ℝ} (hν : 0 < ν) (hL : 0 < L)
    (gain : ∀ {S : ℝ} (hS : 0 < S) (p : Slab M S), solves M b B hS hν p → ∀ j,
      highMoment W j p.1.1 → ∀ᵐ t ∂volume.restrict (Icc 0 S), highMoment W (j+1) (trace M hS p t))
    (x : Slab M L) (hx : solves M b B hL hν x) {δ : ℝ} (hd : 0 < δ) (hle : δ ≤ L) :
    ∀ j, ∃ t ∈ Ioo 0 δ, highMoment W j (trace M hL x t) := by
  intro j
  induction j with
  | zero =>
    apply interior hd hle
    filter_upwards [modes_ae hL x] with t ht
    simpa only [highMoment, pow_zero, one_smul] using ((Lp.memLp (x.1.2.1 t).val).ae_eq ht.symm)
  | succ j ih =>
    obtain ⟨r,hr,good⟩ := ih
    have hrL : r < L := hr.2.trans_le hle
    have hS : 0 < L-r := sub_pos.mpr hrL
    have fits : r+(L-r) ≤ L := by linarith
    let y := suffix (scale M) hL hS hr.1.le fits x
    have gy := gain hS y (suffix_solves M b B hL hS hr.1.le fits hν x hx) j good
    obtain ⟨s,hs,hgood⟩ := interior (sub_pos.mpr hr.2) (sub_le_sub_right hle r) gy
    have hsL : s ∈ Icc 0 (L-r) := ⟨hs.1.le, hs.2.le.trans (sub_le_sub_right hle r)⟩
    refine ⟨s+r, ⟨add_pos hs.1 hr.1, by linarith [hs.2]⟩, ?_⟩
    have eq : trace M hS y s = trace M hL x (s+r) := suffix_trace (scale M) hL hS hr.1.le fits x hsL
    exact (congrArg (highMoment W (j+1)) eq).mp hgood

/-- All orders occur on the actual continuous physical trace at each
strictly positive time, up to and including the original right endpoint. -/
theorem positive_orders (W : Radius M) (b : Bool) (B : H M →L[ℝ] H M →L[ℝ] H M)
    {ν L : ℝ} (hν : 0 < ν) (hL : 0 < L)
    (gain : ∀ {S : ℝ} (hS : 0 < S) (p : Slab M S), solves M b B hS hν p → ∀ j,
      highMoment W j p.1.1 → ∀ᵐ t ∂volume.restrict (Icc 0 S), highMoment W (j+1) (trace M hS p t))
    (readout : ∀ {S : ℝ} (hS : 0 < S) (p : Slab M S), solves M b B hS hν p → ∀ j,
      highMoment W j p.1.1 → ∀ t ∈ Icc 0 S, moment W (j+1) (trace M hS p t))
    (x : Slab M L) (hx : solves M b B hL hν x) (t : ℝ) (ht : t ∈ Ioc 0 L) :
    ∀ j, moment W j (trace M hL x t) := by
  intro j
  cases j with
  | zero => simpa [moment] using Lp.memLp (trace M hL x t).val
  | succ j =>
    obtain ⟨r,hr,good⟩ := good_slices W b B hν hL gain x hx ht.1 ht.2 j
    have hS : 0 < L-r := sub_pos.mpr (hr.2.trans_le ht.2)
    have fits : r+(L-r) ≤ L := by linarith
    have hs : t-r ∈ Icc 0 (L-r) := ⟨sub_nonneg.mpr hr.2.le, sub_le_sub_right ht.2 r⟩
    let y := suffix (scale M) hL hS hr.1.le fits x
    have reg := readout hS y (suffix_solves M b B hL hS hr.1.le fits hν x hx) j good (t-r) hs
    have eq : trace M hS y (t-r) = trace M hL x ((t-r)+r) := suffix_trace (scale M) hL hS hr.1.le fits x hs
    rw [sub_add_cancel] at eq
    exact (congrArg (moment W (j+1)) eq).mp reg

#print axioms good_slices
#print axioms positive_orders
end
end AttackOnStokes.Bridges.CriticalInteriorOrders
