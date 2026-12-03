import Spine.Bridges.StokesEvaluation
namespace AttackOnStokes.Bridges.CriticalLocal
open Set MeasureTheory
open scoped Interval
noncomputable section

section Restrict
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
variable {T h : ℝ} (hh : h ≤ T)
def restrictTime (v : StokesGraph.TimeField V T) : StokesGraph.TimeField V h :=
  ((Lp.memLp v).mono_measure (Measure.restrict_mono (Icc_subset_Icc_right hh) le_rfl)).toLp v
omit [NormedSpace ℝ V] [CompleteSpace V] in
theorem restrict_ae (v : StokesGraph.TimeField V T) :
    (restrictTime hh v : ℝ → V) =ᵐ[volume.restrict (Icc 0 h)] v := MemLp.coeFn_toLp _

theorem prefix_primitive (L : V →L[ℝ] V) (x : StokesGraph.trajectories L T) (hT : 0 < T) (h₀ : 0 < h) :
    (x.1.1,restrictTime hh x.1.2.1,restrictTime hh x.1.2.2) ∈ StokesGraph.trajectories L h := by
  apply (StokesGraph.mem_iff_primitive h₀ L _ _ _).mpr
  have eq := (StokesGraph.mem_iff_primitive hT L _ _ _).mp x.2
  have H := ae_mono (Measure.restrict_mono (Icc_subset_Icc_right hh) le_rfl) eq
  have dv := restrict_ae hh x.1.2.2
  filter_upwards [H,restrict_ae hh x.1.2.1,ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=0) (b:=h))] with r hr h₁ h₂
  rw [h₁,hr]
  congr 1
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le h₂.1]
  have hd : (restrictTime hh x.1.2.2 : ℝ → V) =ᵐ[volume.restrict (Ioc 0 r)] (x.1.2.2 : ℝ → V) :=
    ae_mono (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right h₂.2)) le_rfl) dv
  exact hd.symm

def restrictPath (L : V →L[ℝ] V) (x : StokesGraph.trajectories L T) (hT : 0 < T) (h₀ : 0 < h) : StokesGraph.trajectories L h :=
  ⟨_,prefix_primitive hh L x hT h₀⟩
theorem restrict_fields (L : V →L[ℝ] V) (x : StokesGraph.trajectories L T) (hT : 0 < T) (h₀ : 0 < h) :
    (restrictPath hh L x hT h₀).1 = (x.1.1,restrictTime hh x.1.2.1,restrictTime hh x.1.2.2) := rfl
end Restrict

private theorem restrict_property {V : Type*} [NormedAddCommGroup V] {T h : ℝ} (hh : h ≤ T)
    {P : V → V → Prop} (u v : StokesGraph.TimeField V T) (hp : ∀ᵐ t ∂volume.restrict (Ioc 0 h), P (u t) (v t)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 h), P (restrictTime hh u t) (restrictTime hh v t) := by
  have eq : volume.restrict (Ioc 0 h) = volume.restrict (Icc 0 h) := Measure.restrict_congr_set Ioc_ae_eq_Icc
  rw [eq] at hp
  filter_upwards [hp,restrict_ae hh u,restrict_ae hh v] with t hp hu hv
  simpa only [hu,hv] using hp

set_option maxHeartbeats 2600000 in
theorem extract_prefix {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (L : V →L[ℝ] V) (P : V → V → Prop) {T : ℝ} (hT : 0 < T) (a : V)
    (ready : ∃ h ∈ Ioc 0 T, ∃ p : StokesGraph.trajectories L T, p.1.1=a ∧
      ∀ᵐ r ∂volume.restrict (Ioc 0 h), P (p.1.2.1 r) (p.1.2.2 r)) :
    ∃ h ∈ Ioc 0 T, ∃ y : StokesGraph.trajectories L h, y.1.1=a ∧
      ∀ᵐ r ∂volume.restrict (Icc 0 h), P (y.1.2.1 r) (y.1.2.2 r) := by
  obtain ⟨h,hh,x,ht,hx⟩ := ready
  refine ⟨h,hh,restrictPath hh.2 L x hT hh.1,?_,?_⟩
  · rw [restrict_fields]
    exact ht
  · rw [restrict_fields]
    exact restrict_property hh.2 (P:=P) x.1.2.1 x.1.2.2 hx

theorem trace_restrict {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (R : SpectralTrace.Scale H) {T h : ℝ} (hT : 0 < T) (hh : h ≤ T) (h₀ : 0 < h) (p : StokesEvaluation.X R T) :
    EqOn (StokesEvaluation.trace R h₀ (restrictPath hh R.embed p hT h₀)) (StokesEvaluation.trace R hT p) (Icc 0 h) := by
  let y := restrictPath hh R.embed p hT h₀
  apply Measure.eqOn_of_ae_eq (μ:=volume) (s:=Icc 0 h) (f:=StokesEvaluation.trace R h₀ y) (g:=StokesEvaluation.trace R hT p) ?_
    (StokesEvaluation.trace_cont R h₀ y) ((StokesEvaluation.trace_cont R hT p).mono (Icc_subset_Icc_right hh)) ?_
  · have H := ae_mono (Measure.restrict_mono (Icc_subset_Icc_right hh) le_rfl) (StokesEvaluation.trace_ae R hT p)
    filter_upwards [StokesEvaluation.trace_ae R h₀ y,H,restrict_ae hh p.1.2.1] with r ey ep eu
    exact ey.trans ((congrArg R.embed eu).trans ep.symm)
  · rw [interior_Icc,closure_Ioo h₀.ne]

theorem restrict_satisfies {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (L : V →L[ℝ] V) (P : V → V → Prop) {T h : ℝ} (hh : h ≤ T) (hT : 0 < T) (h₀ : 0 < h)
    (x : StokesGraph.trajectories L T)
    (hx : ∀ᵐ r ∂volume.restrict (Icc 0 T), P (x.1.2.1 r) (x.1.2.2 r)) :
    let y := restrictPath hh L x hT h₀
    ∀ᵐ r ∂volume.restrict (Icc 0 h), P (y.1.2.1 r) (y.1.2.2 r) := by
  apply restrict_property hh
  exact ae_mono (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hh)) le_rfl) hx

#print axioms extract_prefix
#print axioms restrict_satisfies
#print axioms trace_restrict
end
end AttackOnStokes.Bridges.CriticalLocal
