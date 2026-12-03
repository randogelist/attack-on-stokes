import Spine.Bridges.CriticalHighMoments
import Spine.Bridges.CriticalGraphCovariance

namespace AttackOnStokes.Bridges.CriticalTraceMoments
open MeasureTheory Set Filter FourierTrace StokesSpectrum CriticalSmoothingTrace CriticalMetric
open scoped ENNReal Interval Topology ContDiff InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : Model d Ω) {T ν : ℝ}

theorem trace_cov (q : Ω → ℝ) (hq : Measurable q) (odd : ∀ ξ, q (M.reflect ξ) = -q ξ)
    (h : ℝ) (hT : 0 < T) (x y : StokesEvaluation.X (scale M) T)
    (cov : y.val.2.1 = CriticalPhaseAction.time M q hq odd h T x.val.2.1) :
    EqOn (StokesEvaluation.trace (scale M) hT y)
      (fun t => CriticalPhaseAction.space M q hq odd h (StokesEvaluation.trace (scale M) hT x t))
      (Icc 0 T) := by
  apply Measure.eqOn_of_ae_eq (μ:=volume) (s:=Icc 0 T) _ (StokesEvaluation.trace_cont _ _ _)
    ((CriticalPhaseAction.space M q hq odd h).continuous.comp_continuousOn
      (StokesEvaluation.trace_cont _ _ _))
  · rw [interior_Icc,closure_Ioo hT.ne]
  · filter_upwards [StokesEvaluation.trace_ae (scale M) hT y,StokesEvaluation.trace_ae (scale M) hT x,
      CriticalPhaseAction.time_ae M q hq odd h T x.val.2.1] with r hy hx ht
    dsimp only [Function.comp_apply]
    rw [hy,hx]; change J M (y.val.2.1 r) = CriticalPhaseAction.space M q hq odd h (J M (x.val.2.1 r))
    have hy' := (congrArg (fun w : F M T => w r) cov).trans ht
    exact (congrArg (J M) hy').trans
      (CriticalPhaseAction.space_multiplier M q hq odd h (lower M) (x.val.2.1 r)).symm

variable (b : Bool) (hT : 0 < T) (hν : 0 < ν)

/-- The bounded evaluation of actual Stokes data at the indicated time. -/
def eval (t : ℝ) (ht : t ∈ Icc 0 T) : GraphData.Data M T →L[ℝ] Field M :=
  (solenoidal M).subtypeL.comp ((StokesEvaluation.eval (scale M) hT t ht).comp
    (GraphData.solve M b hT hν))

private theorem commonDatum {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : ℝ → X) (k : Ω → ℂ) (v : ι → Ω → Velocity d) (Z : ι → X →L[ℝ] Field M) (m : ℕ)
    (smooth : ContDiffAt ℝ m U 0)
    (phase : ∀ h p, ⇑(Z p (U h)) =ᵐ[M.μ] fun ξ => Complex.exp ((h:ℂ)*k ξ) • v p ξ) :
    ∃ z : X, ∀ p, ⇑(Z p z) =ᵐ[M.μ] fun ξ => (k ξ)^m • v p ξ := by
  obtain ⟨O,hO,hs⟩ := smooth.contDiffOn (m:= (m : WithTop ℕ∞)) le_rfl (by simp)
  let S := interior O
  let V := fun j => iteratedDerivWithin j U S
  have ho : IsOpen S := isOpen_interior
  have hm : (0 : ℝ) ∈ S := mem_interior_iff_mem_nhds.mpr hO
  have hsm := hs.mono (interior_subset (s:=O))
  have step (j : ℕ) (hj : j ≤ m) : ∀ h ∈ S, ∀ p,
      ⇑(Z p (V j h)) =ᵐ[M.μ] fun ξ => ((k ξ)^j * Complex.exp ((h:ℂ)*k ξ)) • v p ξ := by
    induction j with
    | zero => intro h _ p; simpa [V] using phase h p
    | succ j ih =>
      intro h hh p
      have dj := hsm.differentiableOn_iteratedDerivWithin (m:=j)
        (by exact_mod_cast hj) ho.uniqueDiffOn h hh
      have hd : HasDerivAt (V j) (V (j+1) h) h := by
        change HasDerivAt (iteratedDerivWithin j U S) (iteratedDerivWithin (j+1) U S h) h
        rw [iteratedDerivWithin_succ]
        exact dj.hasDerivWithinAt.hasDerivAt (ho.mem_nhds hh)
      let L := Z p
      apply GraphFourierOrbits.derivativeRepresentative
        (g:=fun y ξ => ((k ξ)^j * Complex.exp ((y:ℂ)*k ξ)) • v p ξ)
        (L.hasFDerivAt.comp_hasDerivAt h hd)
      · apply Eventually.of_forall
        intro ξ
        have de := (((Complex.hasDerivAt_exp ((h:ℂ)*k ξ)).comp (h:ℂ)
          ((hasDerivAt_id (h:ℂ)).mul_const (k ξ))).comp_ofReal.const_mul ((k ξ)^j)).smul_const (v p ξ)
        convert de using 1 <;> first | rfl | (congr 1; simp; ring)
      · filter_upwards [ho.mem_nhds hh] with y hy
        exact ih (Nat.le_of_succ_le hj) y hy p
  exact ⟨V m 0, fun p => by simpa using step m le_rfl 0 hm p⟩

/-- The spatial derivative of the physical trace is itself a continuous Hilbert-valued
trace on the entire closed slab. The single representing graph datum works at all times. -/
theorem coordinate {W : Radius M} (D : Direction W) (x : GraphData.Data M T) (m : ℕ)
    (smooth : ContDiffAt ℝ m (fun h => CriticalPhaseAction.data M D.q D.meas D.odd h T x) 0)
    (cov : ∀ h, (GraphData.solve M b hT hν (CriticalPhaseAction.data M D.q D.meas D.odd h T x)).val.2.1 =
      CriticalPhaseAction.time M D.q D.meas D.odd h T (GraphData.solve M b hT hν x).val.2.1) :
    ∃ z : GraphData.Data M T, ∀ t (ht : t ∈ Icc 0 T), ⇑(eval M b hT hν t ht z) =ᵐ[M.μ]
      fun ξ => (((D.q ξ : ℂ)*Complex.I)^m) • eval M b hT hν t ht x ξ := by
  let U := fun h => CriticalPhaseAction.data M D.q D.meas D.odd h T x
  let Z := fun p : Icc (0:ℝ) T => eval M b hT hν p.val p.property
  obtain ⟨z,hz⟩ := commonDatum M U (fun ξ => (D.q ξ : ℂ)*Complex.I)
    (fun p ξ => Z p x ξ) Z m smooth (by
      intro h p
      have e := trace_cov M D.q D.meas D.odd h hT (GraphData.solve M b hT hν x)
        (GraphData.solve M b hT hν (U h)) (cov h) p.property
      change ⇑(StokesEvaluation.trace (scale M) hT (GraphData.solve M b hT hν (U h)) p.val).val =ᵐ[M.μ] _
      rw [e]
      exact GraphPhaseRegularity.translate_ae M D.q D.meas D.odd _ h)
  exact ⟨z,fun t ht => hz ⟨t,ht⟩⟩

/-- Coordinatewise regularity of the translated graph controls the physical radial
trace moment at every time of the closed slab, including both endpoints. -/
theorem radial {W : Radius M} (D : Fin d → Direction W)
    (radius : ∀ ξ, W.ρ ξ = Real.sqrt (∑ i, (D i).q ξ ^ 2))
    (x : GraphData.Data M T) (j : ℕ)
    (smooth : ∀ i, ContDiffAt ℝ j (fun h => CriticalPhaseAction.data M (D i).q
      (D i).meas (D i).odd h T x) 0)
    (cov : ∀ i h, (GraphData.solve M b hT hν (CriticalPhaseAction.data M (D i).q
      (D i).meas (D i).odd h T x)).val.2.1 =
      CriticalPhaseAction.time M (D i).q (D i).meas (D i).odd h T
        (GraphData.solve M b hT hν x).val.2.1) :
    ∀ t ∈ Icc 0 T, moment W j
      (StokesEvaluation.trace (scale M) hT (GraphData.solve M b hT hν x) t) := by
  let k := fun i ξ => ((D i).q ξ : ℂ)*Complex.I
  intro t ht
  let v := eval M b hT hν t ht x
  have hk (i : Fin d) : Measurable (k i) := (Complex.measurable_ofReal.comp (D i).meas).mul_const _
  have each (i : Fin d) : MemLp (fun ξ => (k i ξ)^j • v ξ) 2 M.μ := by
    obtain ⟨z,hz⟩ := coordinate M b hT hν (D i) x j (smooth i) (cov i)
    exact (memLp_congr_ae (hz t ht)).mp (Lp.memLp _)
  have w := GraphFourierOrbits.radialFrequencyMoment k (fun ξ => v ξ) j hk (Lp.memLp v) each
  have weight (ξ : Ω) : Real.sqrt (∑ i, ‖k i ξ‖^2) = W.ρ ξ := by
    rw [radius]; simp [k,Real.norm_eq_abs]
  simp_rw [weight] at w
  exact w

/-- The measured derivative of every order supplied by the graph orbit has a single
continuous representative, uniformly bounded in the original Hilbert norm on Icc 0 T. -/
theorem continuousCoordinate {W : Radius M} (D : Direction W)
    (x : GraphData.Data M T) (j : ℕ)
    (smooth : ContDiffAt ℝ j (fun h => CriticalPhaseAction.data M D.q D.meas D.odd h T x) 0) :
    ∃ (f : ℝ → H M) (C : ℝ), ContinuousOn f (Icc 0 T) ∧ ∀ t (ht : t ∈ Icc 0 T),
      ‖f t‖ ≤ C ∧ ⇑(f t).val =ᵐ[M.μ] fun ξ =>
        (((D.q ξ : ℂ)*Complex.I)^j) • eval M b hT hν t ht x ξ := by
  obtain ⟨z,hz⟩ := coordinate M b hT hν D x j smooth (fun h =>
    CriticalGraphCovariance.solve_high (b:=b) M hT hν
      (CriticalPhaseAction.space M D.q D.meas D.odd h).toContinuousLinearMap
      (CriticalPhaseAction.space_multiplier M D.q D.meas D.odd h) x)
  let f := StokesEvaluation.trace (scale M) hT (GraphData.solve M b hT hν z)
  have hc : ContinuousOn f (Icc 0 T) := StokesEvaluation.trace_cont _ _ _
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=T)).exists_bound_of_continuousOn hc
  exact ⟨f,C,hc,fun t ht => ⟨hC t ht,hz t ht⟩⟩

/-- All-times radial control from the physical translation differentiability alone. -/
theorem nativeRadial {W : Radius M} (D : Fin d → Direction W)
    (radius : ∀ ξ, W.ρ ξ = Real.sqrt (∑ i, (D i).q ξ ^ 2))
    (x : GraphData.Data M T) (j : ℕ)
    (smooth : ∀ i, ContDiffAt ℝ j (fun h => CriticalPhaseAction.data M (D i).q
      (D i).meas (D i).odd h T x) 0) :
    ∀ t ∈ Icc 0 T, moment W j
      (StokesEvaluation.trace (scale M) hT (GraphData.solve M b hT hν x) t) :=
  radial M b hT hν D radius x j smooth (fun i h =>
    CriticalGraphCovariance.solve_high (b:=b) M hT hν
      (CriticalPhaseAction.space M (D i).q (D i).meas (D i).odd h).toContinuousLinearMap
      (CriticalPhaseAction.space_multiplier M (D i).q (D i).meas (D i).odd h) x)

#print axioms nativeRadial
#print axioms continuousCoordinate
#print axioms coordinate
#print axioms radial
end
end AttackOnStokes.Bridges.CriticalTraceMoments
