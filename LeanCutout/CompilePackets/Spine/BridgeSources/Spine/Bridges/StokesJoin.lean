import Spine.Bridges.StokesEvaluation
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Group.Measure

namespace AttackOnStokes.Bridges.StokesJoin
open MeasureTheory Set Filter
open scoped ENNReal Interval
noncomputable section
variable {V : Type*} [NormedAddCommGroup V]
variable {T S : ℝ}

private theorem translate (T : ℝ) : MeasurePreserving (fun t : ℝ => t-T) volume volume := by
  simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-T)

private def joinFun (T S : ℝ) (v w : ℝ → V) (t : ℝ) := (Icc 0 T).indicator v t + (Ioc 0 S).indicator w (t-T)

private theorem before (v w : ℝ → V) {t : ℝ} (ht : t ∈ Icc 0 T) : joinFun T S v w t = v t := by
  simp [joinFun,ht,show t-T ∉ Ioc 0 S from fun H => (not_lt_of_ge (sub_nonpos.mpr ht.2)) H.1]

private theorem after (v w : ℝ → V) {t : ℝ} (ht : t ∈ Ioc T (T+S)) : joinFun T S v w t = w (t-T) := by
  have H : t-T ∈ Ioc 0 S := ⟨sub_pos.mpr ht.1,by linarith [ht.2]⟩
  simp [joinFun,H,show t ∉ Icc 0 T from fun h => (not_lt_of_ge h.2) ht.1]

private theorem mem (v : StokesGraph.TimeField V T) (w : StokesGraph.TimeField V S) :
    MemLp (joinFun T S v w) 2 (volume.restrict (Icc 0 (T+S))) := by
  have h₁ : MemLp ((Icc 0 T).indicator (v : ℝ → V)) 2 volume := (memLp_indicator_iff_restrict measurableSet_Icc).mpr (Lp.memLp v)
  have h₂ : MemLp ((Ioc 0 S).indicator (w : ℝ → V)) 2 volume := (memLp_indicator_iff_restrict measurableSet_Ioc).mpr
    ((Lp.memLp w).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
  exact (h₁.add (h₂.comp_measurePreserving (translate T))).mono_measure Measure.restrict_le_self

def field (v : StokesGraph.TimeField V T) (w : StokesGraph.TimeField V S) : StokesGraph.TimeField V (T+S) := (mem v w).toLp _

theorem field_ae (v : StokesGraph.TimeField V T) (w : StokesGraph.TimeField V S) :
    (field v w : ℝ → V) =ᵐ[volume.restrict (Icc 0 (T+S))] joinFun T S v w := MemLp.coeFn_toLp _

theorem field_property {P : V → V → Prop} (u v : StokesGraph.TimeField V T) (w z : StokesGraph.TimeField V S)
    (hx : ∀ᵐ t ∂volume.restrict (Icc 0 T), P (u t) (v t))
    (hy : ∀ᵐ t ∂volume.restrict (Icc 0 S), P (w t) (z t)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 (T+S)), P (field u w t) (field v z t) := by
  have H := ae_imp_of_ae_restrict hx
  have G := (translate T).quasiMeasurePreserving.ae (ae_imp_of_ae_restrict hy)
  filter_upwards [field_ae u w,field_ae v z,H.filter_mono ae_restrict_le,G.filter_mono ae_restrict_le,
    ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=0) (b:=T+S))] with t hu hv h₁ h₂ ht
  rw [hu,hv]
  by_cases tt : t ≤ T
  · have hh : t ∈ Icc 0 T := ⟨ht.1,tt⟩
    rw [before _ _ hh,before _ _ hh]
    exact h₁ hh
  · have hh : t ∈ Ioc T (T+S) := ⟨lt_of_not_ge tt,ht.2⟩
    rw [after _ _ hh,after _ _ hh]
    exact h₂ ⟨sub_nonneg.mpr hh.1.le,by linarith [ht.2]⟩

variable [NormedSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
theorem left_integral {t : ℝ} (ht : t ∈ Icc 0 T) (hS : 0 ≤ S) (v : StokesGraph.TimeField V T) (w : StokesGraph.TimeField V S) :
    (∫ r in 0..t, field v w r) = ∫ r in 0..t, v r := by
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le ht.1]
  have sub : Ioc 0 t ⊆ Icc 0 (T+S) := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (by linarith [ht.2]))
  filter_upwards [ae_mono (Measure.restrict_mono sub le_rfl) (field_ae v w),ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=0) (b:=t))] with r hr h
  exact hr.trans (before _ _ ⟨h.1.le,h.2.trans ht.2⟩)

omit [CompleteSpace V] in
theorem right_integral {t : ℝ} (ht : t ∈ Icc T (T+S)) (hT : 0 ≤ T) (v : StokesGraph.TimeField V T) (w : StokesGraph.TimeField V S) :
    (∫ r in T..t, field v w r) = ∫ r in 0..(t-T), w r := by
  have eq := intervalIntegral.integral_comp_sub_right (a:=T) (b:=t) (fun r => w r) T
  rw [sub_self] at eq
  rw [← eq]
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le ht.1]
  have sub : Ioc T t ⊆ Icc 0 (T+S) := fun r hr => ⟨hT.trans hr.1.le,hr.2.trans ht.2⟩
  filter_upwards [ae_mono (Measure.restrict_mono sub le_rfl) (field_ae v w),ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=T) (b:=t))] with r hr h
  exact hr.trans (after _ _ ⟨h.1,h.2.trans ht.2⟩)

omit [NormedSpace ℝ V] [CompleteSpace V] in
private theorem interval_mem {a b L : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) (v : StokesGraph.TimeField V L) :
    IntervalIntegrable (fun r => v r) volume a b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (((Lp.memLp v).integrable (by norm_num)).mono_measure
    (Measure.restrict_mono (Icc_subset_Icc ha hb) le_rfl))

theorem primitive (J : V →L[ℝ] V) (x : StokesGraph.trajectories J T) (y : StokesGraph.trajectories J S) (hT : 0 < T) (hS : 0 < S)
    (matchTrace : J y.1.1 = J x.1.1 + ∫ r in 0..T, x.1.2.2 r) :
    (x.1.1,field x.1.2.1 y.1.2.1,field x.1.2.2 y.1.2.2) ∈ StokesGraph.trajectories J (T+S) := by
  apply (StokesGraph.mem_iff_primitive (add_pos hT hS) J _ _ _).mpr
  have hx := ae_imp_of_ae_restrict ((StokesGraph.mem_iff_primitive hT J _ _ _).mp x.2)
  have hy := (translate T).quasiMeasurePreserving.ae (ae_imp_of_ae_restrict ((StokesGraph.mem_iff_primitive hS J _ _ _).mp y.2))
  filter_upwards [field_ae x.1.2.1 y.1.2.1,hx.filter_mono ae_restrict_le,hy.filter_mono ae_restrict_le,
    ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=0) (b:=T+S))] with t hp hx hy ht
  change J (J (field x.1.2.1 y.1.2.1 t)) = _
  rw [hp]
  by_cases h : t ≤ T
  · have H : t ∈ Icc 0 T := ⟨ht.1,h⟩
    rw [before _ _ H,left_integral H hS.le]; exact hx H
  · have h' : T < t := lt_of_not_ge h
    have H : t ∈ Ioc T (T+S) := ⟨h',ht.2⟩
    have p : t-T ∈ Icc 0 S := ⟨sub_nonneg.mpr h'.le,by linarith [ht.2]⟩
    rw [after _ _ H]
    change J (J (y.1.2.1 (t-T))) = _
    rw [hy p,matchTrace,← intervalIntegral.integral_add_adjacent_intervals
      (interval_mem (a:=0) le_rfl hT.le (by linarith : T ≤ T+S) (field x.1.2.2 y.1.2.2))
      (interval_mem hT.le h'.le ht.2 (field x.1.2.2 y.1.2.2)),left_integral ⟨hT.le,le_rfl⟩ hS.le,right_integral ⟨h'.le,ht.2⟩ hT.le]
    abel

def join (J : V →L[ℝ] V) (x : StokesGraph.trajectories J T) (y : StokesGraph.trajectories J S) (hT : 0 < T) (hS : 0 < S)
    (matchTrace : J y.1.1 = J x.1.1 + ∫ r in 0..T, x.1.2.2 r) : StokesGraph.trajectories J (T+S) :=
  ⟨_,primitive J x y hT hS matchTrace⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem embed_injective (R : SpectralTrace.Scale H) : Function.Injective R.embed := by
  intro x y he
  have eq : (fun n => R.cut n x) = fun n => R.cut n y := funext fun n => by
    rw [← R.factor,← R.factor,he]
  exact tendsto_nhds_unique (R.strong x) (eq.symm ▸ R.strong y)

def atTrace (R : SpectralTrace.Scale H) (hT : 0 < T) (hS : 0 < S)
    (x : StokesGraph.trajectories R.embed T) (y : StokesGraph.trajectories R.embed S)
    (hm : y.1.1 = StokesEvaluation.trace R hT x T) : StokesGraph.trajectories R.embed (T+S) :=
  join R.embed x y hT hS (by rw [hm,StokesEvaluation.trace_primitive R hT x T ⟨hT.le,le_rfl⟩])

private theorem atTrace_fields (R : SpectralTrace.Scale H) (hT : 0 < T) (hS : 0 < S)
    (x : StokesGraph.trajectories R.embed T) (y : StokesGraph.trajectories R.embed S)
    (hm : y.1.1 = StokesEvaluation.trace R hT x T) :
    (atTrace R hT hS x y hm).1 = (x.1.1,field x.1.2.1 y.1.2.1,field x.1.2.2 y.1.2.2) := rfl

set_option maxHeartbeats 2600000 in
theorem trace_before (R : SpectralTrace.Scale H) (hT : 0 < T) (hS : 0 < S)
    (x : StokesGraph.trajectories R.embed T) (y : StokesGraph.trajectories R.embed S)
    (hm : y.1.1 = StokesEvaluation.trace R hT x T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    StokesEvaluation.trace R (add_pos hT hS) (atTrace R hT hS x y hm) t = StokesEvaluation.trace R hT x t := by
  apply embed_injective R
  rw [StokesEvaluation.trace_primitive _ _ _ _ ⟨ht.1,by linarith [ht.2]⟩,StokesEvaluation.trace_primitive _ _ _ _ ht]
  rw [atTrace_fields]
  rw [left_integral ht hS.le]

#print axioms trace_before
#print axioms field_property
#print axioms join
end
end AttackOnStokes.Bridges.StokesJoin
