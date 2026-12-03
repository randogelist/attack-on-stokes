import Spine.Bridges.CriticalEndpoint
namespace AttackOnStokes.Bridges.CriticalEndpoint
open MeasureTheory Set Filter FourierTrace StokesSpectrum
open scoped ENNReal Interval Topology
noncomputable section
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : Model d Ω) (b : Bool) (B : H M →L[ℝ] H M →L[ℝ] H M)

def Longer (T ν : ℝ) (hν : 0<ν) (a : H M) (u : ℝ → H M) :=
  ∃ R, ∃ hR : 0<R, T<R ∧ ∃ z : Slab M R, z.1.1=a ∧ solves M b B hR hν z ∧ EqOn (trace M hR z) u (Ico 0 T)

def LocalStart (ν : ℝ) (hν : 0<ν) :=
  ∀ v : H M, ∃ S, ∃ hS : 0<S, ∃ y : Slab M S, y.1.1=v ∧ solves M b B hS hν y

private theorem trace_initial {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (R : SpectralTrace.Scale V) {T : ℝ} (hT : 0 < T)
    (x : StokesGraph.trajectories R.embed T) : StokesEvaluation.trace R hT x 0 = x.1.1 := by
  have he : R.embed (StokesEvaluation.trace R hT x 0) = R.embed x.1.1 := by
    simpa only [intervalIntegral.integral_same, add_zero] using
      StokesEvaluation.trace_primitive R hT x 0 ⟨le_rfl, hT.le⟩
  have hh : (fun n => R.cut n (StokesEvaluation.trace R hT x 0)) = (fun n => R.cut n x.1.1) :=
    funext fun n => by rw [← R.factor, ← R.factor, he]
  exact tendsto_nhds_unique (R.strong _) (hh.symm ▸ R.strong _)

private theorem joined_initial {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (R : SpectralTrace.Scale V) {T S : ℝ} (hT : 0 < T) (hS : 0 < S)
    (x : StokesGraph.trajectories R.embed T) (y : StokesGraph.trajectories R.embed S)
    (hm : y.1.1 = StokesEvaluation.trace R hT x T) :
    (StokesJoin.atTrace R hT hS x y hm).1.1 = x.1.1 := by
  exact (trace_initial R (add_pos hT hS) _).symm.trans
    ((StokesJoin.trace_before R hT hS x y hm ⟨le_rfl, hT.le⟩).trans (trace_initial R hT x))

private theorem pastes {T S ν : ℝ} (hT : 0<T) (hS : 0<S) (hν : 0<ν) (x : Slab M T) (y : Slab M S)
    (xs : solves M b B hT hν x) (ys : solves M b B hS hν y) (hy : y.1.1=trace M hT x T)
    {a : H M} {u : ℝ → H M} (hi : x.1.1=a) (ea : EqOn (trace M hT x) u (Ico 0 T)) : Longer M b B T ν hν a u := by
  refine ⟨T+S, add_pos hT hS, lt_add_of_pos_right _ hS, StokesJoin.atTrace (scale M) hT hS x y hy,
    (joined_initial (scale M) hT hS x y hy).trans hi, join_solves M b B hT hν hS x y xs ys hy, ?_⟩
  intro t ht
  exact (StokesJoin.trace_before (scale M) hT hS x y hy ⟨ht.1, ht.2.le⟩).trans (ea ht)

/-- Finite middle norm at the cap extends the same nonlinear solution via
its genuine endpoint trace, whenever each datum starts a local solution. -/
theorem strict_extension {T ν : ℝ} (hT : 0<T) (hν : 0<ν) (a : H M) (u q : ℝ → H M)
    (hq : MemLp q 4 (volume.restrict (Ioo 0 T))) (p : prefixes M b B hν T a u q) (start : LocalStart M b B ν hν) :
    Longer M b B T ν hν a u := by
  let x := closed M b B hT hν a q hq
  have E := continuation M b B hT hν a u q hq p
  have h := start (trace M hT x T)
  let S := h.choose
  have hS : 0<S := h.choose_spec.choose
  have l : ∃ y : Slab M S, y.1.1=trace M hT x T ∧ solves M b B hS hν y := h.choose_spec.choose_spec
  exact pastes M b B hT hS hν x l.choose E.2.1 l.choose_spec.2 l.choose_spec.1 E.1 E.2.2.1

#print axioms strict_extension
end
end AttackOnStokes.Bridges.CriticalEndpoint
