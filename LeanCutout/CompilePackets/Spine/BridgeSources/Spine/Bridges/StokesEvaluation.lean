import Spine.Bridges.StokesGraph
import Spine.Bridges.SpectralTrace

namespace AttackOnStokes.Bridges.StokesEvaluation

open MeasureTheory Set Filter
open scoped ENNReal Interval Topology InnerProductSpace

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable (R : SpectralTrace.Scale V)
abbrev X (T : ℝ) := StokesGraph.trajectories R.embed T
abbrev F (V : Type*) [NormedAddCommGroup V] (T : ℝ) := StokesGraph.TimeField V T

private theorem model {T : ℝ} (hT : 0 < T) (x : X R T) :
    ∃ p : ℝ → V, ContinuousOn p (Icc 0 T) ∧
      p =ᵐ[volume.restrict (Icc 0 T)] (fun r => R.embed (x.1.2.1 r)) ∧ ∀ t ∈ Icc 0 T,
      ‖p t‖^2 ≤ SpectralTrace.timeSq T (fun r => R.embed (x.1.2.1 r))/T +
        2*Real.sqrt (SpectralTrace.timeSq T (fun r => x.1.2.2 r))*Real.sqrt (SpectralTrace.timeSq T (fun r => x.1.2.1 r)) := by
  obtain ⟨_,p,_,hc,he,hb,_⟩ := SpectralTrace.exists_trace R hT (Lp.memLp x.1.2.1) (Lp.memLp x.1.2.2)
    (StokesGraph.weak_of_mem hT.le R.embed x)
  exact ⟨p,hc,he,hb⟩

def trace {T : ℝ} (hT : 0 < T) (x : X R T) : ℝ → V := (model R hT x).choose

theorem trace_cont {T : ℝ} (hT : 0 < T) (x : X R T) : ContinuousOn (trace R hT x) (Icc 0 T) :=
  (model R hT x).choose_spec.1

theorem trace_ae {T : ℝ} (hT : 0 < T) (x : X R T) :
    trace R hT x =ᵐ[volume.restrict (Icc 0 T)] fun r => R.embed (x.1.2.1 r) :=
  (model R hT x).choose_spec.2.1

theorem trace_primitive {T : ℝ} (hT : 0 < T) (x : X R T) (t : ℝ) (ht : t ∈ Icc 0 T) :
    R.embed (trace R hT x t) = R.embed x.1.1 + ∫ r in 0..t, x.1.2.2 r := by
  have he := (StokesGraph.mem_iff_primitive hT R.embed x.1.1 x.1.2.1 x.1.2.2).mp x.2
  have hi : IntervalIntegrable (fun r => x.1.2.2 r) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr ((Lp.memLp x.1.2.2).integrable (by norm_num))
  have hc : ContinuousOn (fun t => ∫ r in 0..t, x.1.2.2 r) (Icc 0 T) := by
    exact (StokesBand.ac_integral hi).continuousOn.mono (by rw [uIcc_of_le hT.le])
  apply Measure.eqOn_of_ae_eq (μ:=volume) (s:=Icc 0 T) (f:=fun r => R.embed (trace R hT x r))
    (g:=fun t => R.embed x.1.1 + ∫ r in 0..t, x.1.2.2 r) ?_
    (R.embed.continuous.comp_continuousOn (trace_cont R hT x))
    (continuousOn_const.add hc) ?_ ht
  · filter_upwards [trace_ae R hT x,he] with r hr h; exact (congrArg R.embed hr).trans h
  · rw [interior_Icc,closure_Ioo hT.ne]

omit [CompleteSpace V] in
private theorem timeSq_norm {T : ℝ} (f : F V T) : SpectralTrace.timeSq T (fun r => f r) = ‖f‖^2 := by
  rw [← real_inner_self_eq_norm_sq f,L2.inner_def]
  exact integral_congr_ae (.of_forall fun _ => (real_inner_self_eq_norm_sq _).symm)

theorem trace_bound {T : ℝ} (hT : 0 < T) (x : X R T) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖trace R hT x t‖^2 ≤ (‖R.embed‖^2/T + 2)*‖x‖^2 := by
  let u := x.1.2.1; let v := x.1.2.2
  have h := (model R hT x).choose_spec.2.2 t ht
  have e : SpectralTrace.timeSq T (fun r => R.embed (u r)) = ‖R.embed.compLp u‖^2 := by
    rw [← timeSq_norm]; apply integral_congr_ae
    filter_upwards [R.embed.coeFn_compLp u] with r h; rw [h]
  change ‖trace R hT x t‖^2 ≤ SpectralTrace.timeSq T (fun r => R.embed (u r))/T +
    2*Real.sqrt (SpectralTrace.timeSq T (fun r => v r))*Real.sqrt (SpectralTrace.timeSq T (fun r => u r)) at h
  rw [e,timeSq_norm,timeSq_norm,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)] at h
  have hu : ‖u‖ ≤ ‖x‖ := (le_max_left _ _).trans (le_max_right _ _)
  have hv : ‖v‖ ≤ ‖x‖ := (le_max_right _ _).trans (le_max_right _ _)
  have he := R.embed.norm_compLp_le u
  calc
    _ ≤ _ := h
    _ ≤ (‖R.embed‖*‖x‖)^2/T + 2*‖x‖*‖x‖ := by gcongr; exact he.trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
    _ = _ := by ring

/-- Bounded evaluation of the unique continuous middle-space representative. -/
def eval {T : ℝ} (hT : 0 < T) (t : ℝ) (ht : t ∈ Icc 0 T) : X R T →L[ℝ] V :=
  let L : X R T →ₗ[ℝ] V := {
    toFun x := trace R hT x t
    map_add' x y := by
      apply Measure.eqOn_of_ae_eq (μ:=volume) (s:=Icc 0 T) (f:=trace R hT (x+y)) (g:=fun r => trace R hT x r + trace R hT y r)
        ?_ (trace_cont _ _ _) ((trace_cont _ _ _).add (trace_cont _ _ _)) ?_ ht
      · filter_upwards [trace_ae R hT (x+y),trace_ae R hT x,trace_ae R hT y,Lp.coeFn_add x.1.2.1 y.1.2.1] with r ha hx hy hr
        rw [ha,hx,hy]; change R.embed ((x.1.2.1+y.1.2.1) r) = _; rw [hr]; exact map_add _ _ _
      · rw [interior_Icc,closure_Ioo hT.ne]
    map_smul' c x := by
      apply Measure.eqOn_of_ae_eq (μ:=volume) (s:=Icc 0 T) (f:=trace R hT (c • x)) (g:=fun r => c • trace R hT x r)
        ?_ (trace_cont _ _ _) (continuousOn_const.smul (trace_cont _ _ _)) ?_ ht
      · filter_upwards [trace_ae R hT (c • x),trace_ae R hT x,Lp.coeFn_smul c x.1.2.1] with r ha hx hr
        rw [ha,hx]; change R.embed ((c • x.1.2.1) r) = _; rw [hr]; exact map_smul _ _ _
      · rw [interior_Icc,closure_Ioo hT.ne] }
  L.mkContinuous (Real.sqrt (‖R.embed‖^2/T+2)) (fun x => by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow,Real.sq_sqrt (by positivity)]; exact trace_bound R hT x t ht)

#print axioms eval

end
end AttackOnStokes.Bridges.StokesEvaluation
