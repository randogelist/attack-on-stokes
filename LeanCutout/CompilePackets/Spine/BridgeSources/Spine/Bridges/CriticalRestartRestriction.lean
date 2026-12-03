import Spine.Bridges.CriticalLifetime
import Mathlib.Dynamics.Ergodic.MeasurePreserving

namespace AttackOnStokes.Bridges.CriticalRestartRestriction

open MeasureTheory Set FourierTrace StokesSpectrum CriticalEndpoint
open scoped ENNReal Interval

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 1000000

private theorem time_integrable {V : Type*} [NormedAddCommGroup V] {L u v : ℝ} (f : StokesGraph.TimeField V L)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ L) :
    IntervalIntegrable (fun t => f t) volume u v :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr
    (((Lp.memLp f).integrable (by norm_num)).mono_measure
      (Measure.restrict_mono (Icc_subset_Icc hu hv) le_rfl))

private theorem shifted_mem {L S r t : ℝ} (hr : 0 ≤ r) (hL : r+S ≤ L) (ht : t ∈ Icc 0 S) :
    t+r ∈ Icc 0 L := ⟨add_nonneg ht.1 hr, by linarith [ht.2]⟩

private theorem shifted_ae {L S r : ℝ} (hr : 0 ≤ r) (hL : r+S ≤ L) {P : ℝ → Prop}
    (h : ∀ᵐ t ∂volume.restrict (Icc 0 L), P t) :
    ∀ᵐ t ∂volume.restrict (Icc 0 S), P (t+r) := by
  have H := (measurePreserving_add_right (volume : Measure ℝ) r).quasiMeasurePreserving.ae
    (ae_imp_of_ae_restrict h)
  filter_upwards [H.filter_mono ae_restrict_le, ae_restrict_mem (μ := volume)
    (measurableSet_Icc (a := 0) (b := S))] with t hp ht
  exact hp (shifted_mem hr hL ht)

private theorem shifted_memLp {V : Type*} [NormedAddCommGroup V] {L S r : ℝ}
    (hr : 0 ≤ r) (hL : r+S ≤ L) {f : ℝ → V}
    (h : MemLp f 2 (volume.restrict (Icc 0 L))) :
    MemLp (fun t => f (t+r)) 2 (volume.restrict (Icc 0 S)) := by
  have hi := (memLp_indicator_iff_restrict measurableSet_Icc).mpr h
  have hs := (hi.comp_measurePreserving (measurePreserving_add_right (volume : Measure ℝ) r)).mono_measure
    (Measure.restrict_le_self (s := Icc 0 S))
  apply hs.ae_eq
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := S))] with t ht
  exact Set.indicator_of_mem (shifted_mem hr hL ht) f

/-- Restrict an actual graph time field to an interior interval and reset its clock. -/
def suffixField {V : Type*} [NormedAddCommGroup V] {L S r : ℝ} (hr : 0 ≤ r) (hL : r+S ≤ L)
    (f : StokesGraph.TimeField V L) : StokesGraph.TimeField V S :=
  (shifted_memLp hr hL (Lp.memLp f)).toLp _

theorem suffixField_ae {V : Type*} [NormedAddCommGroup V] {L S r : ℝ}
    (hr : 0 ≤ r) (hL : r+S ≤ L) (f : StokesGraph.TimeField V L) :
    (suffixField hr hL f : ℝ → V) =ᵐ[volume.restrict (Icc 0 S)] fun t => f (t+r) :=
  MemLp.coeFn_toLp _

private theorem suffix_integral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {L S r t : ℝ} (hr : 0 ≤ r) (hL : r+S ≤ L)
    (ht : t ∈ Icc 0 S) (f : StokesGraph.TimeField V L) :
    (∫ z in 0..t, suffixField hr hL f z) = ∫ z in r..t+r, f z := by
  calc
    _ = ∫ z in 0..t, f (z+r) := by
      apply intervalIntegral.integral_congr_ae_restrict
      rw [uIoc_of_le ht.1]
      exact ae_mono (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) le_rfl)
        (suffixField_ae hr hL f)
    _ = _ := by simpa only [zero_add] using
        intervalIntegral.integral_comp_add_right (a := 0) (b := t) (fun z => f z) r

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable (R : SpectralTrace.Scale V)

/-- A time-shifted suffix of the actual graph. Its initial value is the
continuous trace at the chosen time and its two fields are the shifted
high and derivative coordinates of the original path. -/
def suffix {L S r : ℝ} (hL : 0 < L) (hS : 0 < S) (hr : 0 ≤ r) (hfit : r+S ≤ L)
    (x : StokesEvaluation.X R L) : StokesEvaluation.X R S := by
  refine ⟨(StokesEvaluation.trace R hL x r, suffixField hr hfit x.1.2.1, suffixField hr hfit x.1.2.2), ?_⟩
  apply (StokesGraph.mem_iff_primitive hS R.embed _ _ _).mpr
  have old := (StokesGraph.mem_iff_primitive hL R.embed _ _ _).mp x.2
  have rL : r ≤ L := by linarith
  have base := StokesEvaluation.trace_primitive R hL x r ⟨hr, rL⟩
  filter_upwards [suffixField_ae hr hfit x.1.2.1, shifted_ae hr hfit old,
    ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := S))] with t hf ho ht
  rw [hf, suffix_integral hr hfit ht, base]
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (time_integrable x.1.2.2 le_rfl hr rL)
    (time_integrable x.1.2.2 hr (le_add_of_nonneg_left ht.1) (shifted_mem hr hfit ht).2)
  simpa only [add_assoc,hi] using ho


/-- The continuous trace of a suffix equals the shifted original trace at
every time, including the instant of restart. -/
theorem suffix_trace {L S r : ℝ} (hL : 0 < L) (hS : 0 < S) (hr : 0 ≤ r) (hfit : r+S ≤ L)
    (x : StokesEvaluation.X R L) :
    EqOn (StokesEvaluation.trace R hS (suffix R hL hS hr hfit x))
      (fun t => StokesEvaluation.trace R hL x (t+r)) (Icc 0 S) := by
  apply Measure.eqOn_of_ae_eq (μ := volume) (s := Icc 0 S) _ (StokesEvaluation.trace_cont R hS _)
    ((StokesEvaluation.trace_cont R hL x).comp (continuous_add_const r).continuousOn
      (fun _ ht => shifted_mem hr hfit ht)) ?_
  · filter_upwards [StokesEvaluation.trace_ae R hS (suffix R hL hS hr hfit x),
      shifted_ae hr hfit (StokesEvaluation.trace_ae R hL x),
      suffixField_ae hr hfit x.1.2.1] with t hs ho hf
    exact hs.trans ((congrArg R.embed hf).trans ho.symm)
  · rw [interior_Icc, closure_Ioo hS.ne]

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : Model d Ω)

/-- Time restriction preserves the unforced physical graph equation, with
no regularity hypothesis on the datum at the chosen restart. -/
theorem suffix_solves (b : Bool) (B : H M →L[ℝ] H M →L[ℝ] H M) {L S r ν : ℝ}
    (hL : 0 < L) (hS : 0 < S) (hr : 0 ≤ r) (hfit : r+S ≤ L) (hν : 0 < ν)
    (x : Slab M L) (hx : solves M b B hL hν x) :
    solves M b B hS hν (suffix (scale M) hL hS hr hfit x) := by
  apply (solves_iff M b B hS hν _).mpr
  filter_upwards [shifted_ae hr hfit ((solves_iff M b B hL hν x).mp hx),
    suffixField_ae hr hfit x.1.2.1, suffixField_ae hr hfit x.1.2.2] with t ht hhi hder
  change fieldEquation M b B ν (suffixField hr hfit x.1.2.1 t) (suffixField hr hfit x.1.2.2 t)
  simpa only [hhi, hder] using ht


/-- Every separately solved restart from the actual datum equals the shifted
suffix of the original physical solution by native graph uniqueness. -/
theorem restart_eq_suffix (b : Bool) (B : H M →L[ℝ] H M →L[ℝ] H M) {L S r ν : ℝ}
    (hL : 0 < L) (hS : 0 < S) (hr : 0 ≤ r) (hfit : r+S ≤ L) (hν : 0 < ν)
    (emb : CriticalLifetime.Embeddings M b hν)
    (x : Slab M L) (y : Slab M S) (hx : solves M b (-B) hL hν x) (hy : solves M b (-B) hS hν y)
    (hi : y.1.1 = trace M hL x r) :
    y = suffix (scale M) hL hS hr hfit x :=
  CriticalLifetime.unique_slab M b B hν hS emb y _ hi hy
    (suffix_solves M b (-B) hL hS hr hfit hν x hx)

/-- Every space-time Fourier moment of the high coordinate restricts to the
actual shifted graph with the same frequency weight. This works for radial
or directional weights, including on the mean-zero lattice. -/
theorem suffix_high_weight [SFinite M.μ] {L S r : ℝ} (hL : 0 < L) (hS : 0 < S)
    (hr : 0 ≤ r) (hfit : r+S ≤ L) (x : Slab M L) (w : Ω → ℝ)
    (h : MemLp (fun z : ℝ × Ω => w z.2 • (x.1.2.1 z.1).val z.2) 2
      ((volume.restrict (Icc 0 L)).prod M.μ)) :
    MemLp (fun z : ℝ × Ω => w z.2 • ((suffix (scale M) hL hS hr hfit x).1.2.1 z.1).val z.2) 2
      ((volume.restrict (Icc 0 S)).prod M.μ) := by
  let f : ℝ → ℝ := fun t => t+r
  have shift : MeasurePreserving f volume volume := measurePreserving_add_right volume r
  have domain : Icc 0 S ⊆ f ⁻¹' Icc 0 L := fun _ ht => shifted_mem hr hfit ht
  have mp := (shift.restrict_preimage (measurableSet_Icc (a := 0) (b := L))).prod
    (MeasurePreserving.id M.μ)
  have hh := (h.comp_measurePreserving mp).mono_measure
    (Measure.prod_mono (Measure.restrict_mono domain le_rfl) (le_refl M.μ))
  apply hh.ae_eq
  have fields := (Measure.quasiMeasurePreserving_fst (ν := M.μ)).ae (suffixField_ae hr hfit x.1.2.1)
  filter_upwards [fields] with z hz
  change w z.2 • (x.1.2.1 (z.1+r)).val z.2 = w z.2 • (suffixField hr hfit x.1.2.1 z.1).val z.2
  rw [hz]

/-- On a solution slab with the registered datum the shifted continuous
trace reads the original canonical velocity at every physical time. -/
theorem suffix_canonical (b : Bool) (B : H M →L[ℝ] H M →L[ℝ] H M) {L S r ν : ℝ}
    (hL : 0 < L) (hS : 0 < S) (hr : 0 ≤ r) (hfit : r+S ≤ L) (hν : 0 < ν)
    (emb : CriticalLifetime.Embeddings M b hν) (a : H M) (x : Slab M L)
    (hi : x.1.1 = a) (hx : solves M b (-B) hL hν x) :
    EqOn (trace M hS (suffix (scale M) hL hS hr hfit x))
      (fun t => CriticalLifetime.velocity M b B hν a (t+r)) (Icc 0 S) := by
  intro t ht
  exact (suffix_trace (scale M) hL hS hr hfit x ht).trans
    (CriticalLifetime.velocity_eq M b B hν a emb hL x hi hx (shifted_mem hr hfit ht))

#print axioms suffix_high_weight
#print axioms suffix_canonical

#print axioms suffix
#print axioms suffix_trace
#print axioms suffix_solves
#print axioms restart_eq_suffix

end
end AttackOnStokes.Bridges.CriticalRestartRestriction
