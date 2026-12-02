import Spine.Bridges.PeriodicStokes

namespace AttackOnStokes.Bridges.PeriodicGraph
open MeasureTheory Set Filter FourierTrace
open scoped ENNReal Interval Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000
variable {d : ℕ} (h : Bool)

private abbrev S {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) :=
  StokesSpectrum.graphEquiv (M (d:=d) h) (!h) hT hν

private abbrev middle {T : ℝ} (hT : 0 < T) (t : ℝ) (x : X (d:=d) h T) :=
  StokesEvaluation.trace (scale (M (d:=d) h)) hT x t

/-- The pullback graph norm, the two ordinary trace budgets and the true
cutoff solutions use the same differential equation and first trace. -/
def context {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) :
    M4_1T.Context (H (d:=d) h) (F (d:=d) h T) (X (d:=d) h T) where
  nu := ν
  coords := S (d:=d) h hT hν
  solve a f := (S (d:=d) h hT hν).symm (a,f)
  graphSq x := ‖(S (d:=d) h hT hν x).1‖^2 + ‖(S (d:=d) h hT hν x).2‖^2 / ν
  dataSq a := ‖a‖^2
  forceSq f := ‖f‖^2
  band n a f := (S (d:=d) h hT hν).symm (StokesSpectrum.P (M (d:=d) h) n a,(StokesSpectrum.P (M (d:=d) h) n).compLp f)
  traceBudget x := sSup ((fun t => ‖middle (d:=d) h hT t x‖^2) '' Icc 0 T)
  smoothingBudget x := ν*‖x.1.2.1‖^2
  budgetConstant := gapFactor h + (gapFactor h)^2
  evalAt := middle (d:=d) h hT
  heatAt t a := middle (d:=d) h hT t ((S (d:=d) h hT hν).symm (a,0))
  retardedForce t f := middle (d:=d) h hT t ((S (d:=d) h hT hν).symm (0,f))
  horizon := T

private def coordinateValue {T ν : ℝ} (k : Lattice d) (t : ℝ) (af : H (d:=d) h × F (d:=d) h T) :=
  Real.exp (-(ν*latticeEigen k)*t) • point h k af.1 +
    ∫ r in 0..t, (Real.sqrt ((M (d:=d) h).m k)*Real.exp (-(ν*latticeEigen k)*(t-r))) • point h k (af.2 r)

private theorem mode_coordinates {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν)
    (x : X (d:=d) h T) (k : Lattice d) (t : ℝ) (ht : t ∈ Icc 0 T) :
    point h k (middle (d:=d) h hT t x) = coordinateValue (ν:=ν) h k t (S (d:=d) h hT hν x) := by
  unfold S; rw [StokesSpectrum.graphEquiv_apply]
  exact mode_formula (ν:=ν) h hT x k t ht

private theorem pullback {U W Z : Type*} (e : U → W) (inv : W → U)
    (left : ∀ a, e (inv a) = a) (read : U → Z) (q : W → Z)
    (hm : ∀ x, read x = q (e x)) (a : W) : read (inv a) = q a :=
  (hm (inv a)).trans (congrArg q (left a))

/-- Frequencywise evaluation of the inverse on arbitrary physical data and
forcing. The square-root weight translates the lower Sobolev coordinates
of the forcing into the middle order. -/
theorem inverse_mode {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (a : H (d:=d) h) (f : F (d:=d) h T)
    (k : Lattice d) (t : ℝ) (ht : t ∈ Icc 0 T) :
    point h k ((context (d:=d) h hT hν).evalAt t ((context (d:=d) h hT hν).solve a f)) =
      Real.exp (-(ν*latticeEigen k)*t) • point h k a +
      ∫ r in 0..t, (Real.sqrt ((M (d:=d) h).m k)*Real.exp (-(ν*latticeEigen k)*(t-r))) • point h k (f r) := by
  exact pullback (S (d:=d) h hT hν) (S (d:=d) h hT hν).symm (S (d:=d) h hT hν).apply_symm_apply
    (fun x => point h k (middle (d:=d) h hT t x)) (coordinateValue (ν:=ν) h k t)
    (fun x => mode_coordinates h hT hν x k t ht) (a,f)

theorem heat_mode {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (a : H (d:=d) h)
    (k : Lattice d) (t : ℝ) (ht : t ∈ Icc 0 T) :
    point h k ((context (d:=d) h hT hν).heatAt t a) = Real.exp (-(ν*latticeEigen k)*t) • point h k a := by
  have hm := inverse_mode h hT hν a 0 k t ht
  have hi : (∫ r in 0..t, (Real.sqrt ((M (d:=d) h).m k)*Real.exp (-(ν*latticeEigen k)*(t-r))) • point h k ((0 : F (d:=d) h T) r)) = 0 := by
    rw [intervalIntegral.integral_of_le ht.1]
    apply setIntegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_imp_of_ae_restrict (Lp.coeFn_zero (E:=H (d:=d) h) (p:=2) (μ:=volume.restrict (Icc 0 T)))] with r hr hrr
    have e : (0 : F (d:=d) h T) r = (0 : H (d:=d) h) := hr ⟨hrr.1.le,hrr.2.trans ht.2⟩
    rw [e,map_zero,smul_zero]
  rw [hi,add_zero] at hm; exact hm

theorem retarded_mode {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (f : F (d:=d) h T)
    (k : Lattice d) (t : ℝ) (ht : t ∈ Icc 0 T) :
    point h k ((context (d:=d) h hT hν).retardedForce t f) =
      ∫ r in 0..t, (Real.sqrt ((M (d:=d) h).m k)*Real.exp (-(ν*latticeEigen k)*(t-r))) • point h k (f r) := by
  have hm := inverse_mode h hT hν 0 f k t ht
  rw [map_zero,smul_zero,zero_add] at hm
  exact hm

/-- The homogeneous and inhomogeneous unit-torus inverse estimates hold
separately, with bounds C and C² for its trace and smoothing. -/
theorem budgets {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (a : H (d:=d) h) (f : F (d:=d) h T) :
    let ctx := context (d:=d) h hT hν
    let x := ctx.solve a f
    let G := ‖a‖^2+‖f‖^2/ν
    ctx.traceBudget x ≤ gapFactor h*G ∧ ctx.smoothingBudget x ≤ gapFactor h^2*G := by
  let m := M (d:=d) h
  let x := (S (d:=d) h hT hν).symm (a,f)
  let p := StokesEvaluation.trace (scale m) hT x
  have he : S (d:=d) h hT hν x = (a,f) := (S (d:=d) h hT hν).apply_symm_apply _
  let weight (af : H (d:=d) h × F (d:=d) h T) := ‖af.1‖^2+‖af.2‖^2/ν
  have hw : weight (S (d:=d) h hT hν x) = weight (a,f) := congrArg weight he
  have hb := StokesGap.estimate (StokesSpectrum.spectrum m (!h)) (gap (d:=d) h) hν hT x p (StokesEvaluation.trace_primitive (scale m) hT x)
  change (∀ t ∈ Icc 0 T, ‖p t‖^2 ≤ gapFactor h * weight (S (d:=d) h hT hν x)) ∧ ν*‖x.1.2.1‖^2 ≤ gapFactor h^2 * weight (S (d:=d) h hT hν x) at hb
  have h1 := hb.1
  have h2 := hb.2
  refine ⟨?_, h2.trans_eq (congrArg (fun q => gapFactor h^2*q) hw)⟩
  change sSup ((fun t => ‖p t‖^2) '' Icc 0 T) ≤ gapFactor h*(‖a‖^2+‖f‖^2/ν)
  have non : (Icc (0:ℝ) T).Nonempty := ⟨0,left_mem_Icc.mpr hT.le⟩
  apply csSup_le (non.image (fun t => ‖p t‖^2))
  rintro _ ⟨t,ht,rfl⟩; exact (h1 t ht).trans_eq (congrArg (fun q => gapFactor h*q) hw)

/-- Both periodic graph conventions give a two-sided onto isometry in
the selected weighted norm, with their own ordinary-space estimates. -/
theorem native_conclusion {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) :
    M4_1T.conclusion (context (d:=d) h hT hν) := by
  refine ⟨StokesSpectrum.graph_band_tendsto (M (d:=d) h) (!h) hT hν,⟨⟨fun a f => (S (d:=d) h hT hν).apply_symm_apply (a,f),
    fun x => (S (d:=d) h hT hν).symm_apply_apply x⟩,?_⟩,⟨?_,?_⟩⟩
  · intro a f t ht
    let L := (StokesEvaluation.eval (scale (M (d:=d) h)) hT t ht).comp (S (d:=d) h hT hν).symm.toContinuousLinearMap
    change L (a,f) = L (a,0) + L (0,f)
    rw [← map_add]; simp
  · intro a f
    change ‖((S (d:=d) h hT hν) ((S (d:=d) h hT hν).symm (a,f))).1‖^2 + ‖((S (d:=d) h hT hν) ((S (d:=d) h hT hν).symm (a,f))).2‖^2 / ν = _
    rw [ContinuousLinearEquiv.apply_symm_apply]; rfl
  · intro a f
    have B := budgets (d:=d) h hT hν a f
    change _ ≤ (gapFactor h + gapFactor h^2)*(‖a‖^2+‖f‖^2/ν)
    rw [add_mul]; exact add_le_add B.1 B.2


private theorem uniform_trace {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (R : SpectralTrace.Scale V) {T : ℝ} (hT : 0 < T) {u : ℕ → StokesGraph.trajectories R.embed T}
    {x : StokesGraph.trajectories R.embed T} (hu : Tendsto u atTop (𝓝 x)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, ‖StokesEvaluation.trace R hT (u n) t-StokesEvaluation.trace R hT x t‖ < ε := by
  have hh : Tendsto (fun n => (‖R.embed‖^2/T + 2)*‖u n-x‖^2) atTop (𝓝 0) := by
    simpa using (((hu.sub (tendsto_const_nhds (x:=x))).norm.pow 2).const_mul (‖R.embed‖^2/T+2))
  filter_upwards [hh.eventually_lt_const (sq_pos_of_pos hε)] with n hn t ht
  have hb := StokesEvaluation.trace_bound R hT (u n-x) t ht
  change ‖StokesEvaluation.eval R hT t ht (u n-x)‖^2 ≤ _ at hb
  rw [map_sub] at hb
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (hb.trans_lt hn)

/-- Band convergence also holds in the uniform-in-time middle norm, in
addition to the two intersection norms in the graph topology. -/
theorem uniform_bands {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (a : H (d:=d) h) (f : F (d:=d) h T) (ε : ℝ) (hε : 0 < ε) :
    let ctx := context (d:=d) h hT hν
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, ‖ctx.evalAt t (ctx.band n a f)-ctx.evalAt t (ctx.solve a f)‖ < ε :=
  uniform_trace (scale (M (d:=d) h)) hT (StokesSpectrum.graph_band_tendsto (M (d:=d) h) (!h) hT hν a f) ε hε

#print axioms uniform_bands

#print axioms native_conclusion
#print axioms heat_mode
#print axioms retarded_mode
#print axioms inverse_mode

end
end AttackOnStokes.Bridges.PeriodicGraph
