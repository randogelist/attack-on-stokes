import Spine.Bridges.O4PeriodicFrechetDatum
import Spine.Bridges.CriticalGraphCovariance
import Spine.Bridges.NestedFourierOrbits

/-! # O4: smooth translation orbits of the actual periodic half-line graph

The critical inverse is sufficient for all-order spatial orbit
regularity of an admitted solution with smooth physical datum.
The normalized forcing is translated in its actual half-line Bochner
space, not in unrelated finite-window spaces. Covariance follows by
restriction to the registered signed finite-window graphs and separation.

The final forcing theorem retains a genuine global L²(time; L²(mode))
representative for every directional moment. This is stronger than
slice-wise membership alone. Radial combination, the compatible
trajectory tower and its Bastiani atlas are subsequent obligations.

Source candidate only; no native compilation receipt.
-/
namespace AttackOnStokes.Bridges.O4PeriodicGlobalOrbit

open MeasureTheory Set Filter FourierTrace StokesSpectrum
open O4PeriodicHalfLine O4PeriodicDataTower
open scoped ENNReal Interval Topology ContDiff InnerProductSpace

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 80000

variable (q : ℕ)

abbrev Force := StrongMeasureman.GlobalForcing.HalfLine (V q)
abbrev Dir (i : Fin (q+2)) :=
  CriticalSmoothingTrace.periodicDirection (d:=q+2) true i
private abbrev halfMeasure : Measure ℝ := volume.restrict (Ici (0:ℝ))

abbrev space (i : Fin (q+2)) (h : ℝ) : V q →ₗᵢ[ℝ] V q :=
  CriticalPhaseAction.space (model q) (Dir q i).q (Dir q i).meas (Dir q i).odd h

abbrev windowPhase (i : Fin (q+2)) (h T : ℝ) : Window q T →ₗᵢ[ℝ] Window q T :=
  CriticalPhaseAction.data (model q) (Dir q i).q (Dir q i).meas (Dir q i).odd h T

/-- The spatial phase is an isometry on the actual half-line forcing channel. -/
def time (i : Fin (q+2)) (h : ℝ) : Force q →ₗᵢ[ℝ] Force q where
  __ := ((space q i h).toContinuousLinearMap.compLpL 2 halfMeasure).toLinearMap
  norm_map' f := by
    have e : ∀ᵐ t ∂halfMeasure,
        ‖(space q i h).toContinuousLinearMap.compLp f t‖ = ‖f t‖ := by
      filter_upwards [(space q i h).toContinuousLinearMap.coeFn_compLp f] with t ht
      rw [ht]
      exact (space q i h).norm_map _
    simpa only [Lp.norm_def] using
      congrArg ENNReal.toReal (eLpNorm_congr_norm_ae (p:=2) e)

theorem time_ae (i : Fin (q+2)) (h : ℝ) (f : Force q) :
    ⇑(time q i h f) =ᵐ[halfMeasure] fun t => space q i h (f t) :=
  (space q i h).toContinuousLinearMap.coeFn_compLp f

theorem space_zero (i : Fin (q+2)) (a : V q) : space q i 0 a = a :=
  CriticalPhaseAction.space_zero (model q) (Dir q i).q (Dir q i).meas (Dir q i).odd a

theorem time_zero (i : Fin (q+2)) (f : Force q) : time q i 0 f = f := by
  apply Lp.ext
  filter_upwards [time_ae q i 0 f] with t ht
  exact ht.trans (space_zero q i _)

/-- Strong continuity is proved in the full half-line norm by a
dominating integrable function, independent of any finite horizon. -/
theorem time_continuous (i : Fin (q+2)) (f : Force q) :
    Continuous (fun h => time q i h f) := by
  apply continuous_iff_continuousAt.mpr
  intro h
  let U := fun y => time q i y f
  let err := fun y t => space q i y (f t)-space q i h (f t)
  apply GraphPhaseRegularity.strongLimit (𝓝 h) U (U h) err _ (fun t => 4*‖f t‖^2)
  · exact ((Lp.memLp f).integrable_norm_pow (p:=2) (by decide)).const_mul 4
  · exact .of_forall fun y => .of_forall fun t => by
      have le := norm_sub_le (space q i y (f t)) (space q i h (f t))
      simp only [LinearIsometry.norm_map] at le
      exact (pow_le_pow_left₀ (norm_nonneg _) le 2).trans_eq (by ring)
  · intro t
    have hc := (CriticalPhaseAction.space_continuous (model q)
      (Dir q i).q (Dir q i).meas (Dir q i).odd (f t)).continuousAt (x:=h)
    simpa [err] using hc.tendsto.sub (tendsto_const_nhds (x:=space q i h (f t)))
  · intro y
    exact (Lp.coeFn_sub _ _).trans ((time_ae q i y f).sub (time_ae q i h f))

/-- The actual phase on the global Stokes initial-plus-forcing coordinates. -/
def phase (i : Fin (q+2)) (h : ℝ) : Coordinate q →ₗᵢ[ℝ] Coordinate q :=
  (space q i h).withLpProdMap 2 (time q i h)

theorem phase_zero (i : Fin (q+2)) (x : Coordinate q) : phase q i 0 x = x := by
  apply WithLp.ofLp_injective 2
  exact Prod.ext (space_zero q i _) (time_zero q i _)

theorem phase_continuous (i : Fin (q+2)) (x : Coordinate q) :
    Continuous (fun h => phase q i h x) := by
  let W := O4PeriodicAtlas.coordinates q
  exact W.symm.continuous.comp
    ((CriticalPhaseAction.space_continuous (model q)
      (Dir q i).q (Dir q i).meas (Dir q i).odd x.fst).prodMk (time_continuous q i x.snd))

/-- Restricting the global phase recovers the original finite-window
phase on both coordinates. No compatibility hypothesis is introduced. -/
theorem restriction_phase (i : Fin (q+2)) (h T : ℝ) (x : Coordinate q) :
    restriction q T (phase q i h x) =
      windowPhase q i h T (restriction q T x) := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · rfl
  · apply Lp.ext
    have hm : volume.restrict (Icc 0 T) ≤ halfMeasure :=
      Measure.restrict_mono_set _ (fun _ ht => ht.1)
    filter_upwards [restriction_ae q T (phase q i h x),
      (time_ae q i h x.snd).filter_mono (ae_mono hm),
      CriticalPhaseAction.time_ae (model q) (Dir q i).q (Dir q i).meas
        (Dir q i).odd h T (restriction q T x).snd,
      restriction_ae q T x] with t ha hb hc hd
    exact ha.trans (hb.trans ((congrArg (space q i h) hd.symm).trans hc.symm))

theorem window_product_covariant {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν)
    (i : Fin (q+2)) (h : ℝ) (u v : Window q T) :
    windowPhase q i h T (O4PeriodicGraph.windowProduct q hT hν u v) =
      O4PeriodicGraph.windowProduct q hT hν
        (windowPhase q i h T u) (windowPhase q i h T v) := by
  let M := model q
  let B := SpatialFlux.Periodic.B q true
  let A := space q i h
  have adv (a b : V q) : A (B a b) = B (A a) (A b) :=
    CriticalFluxPhase.periodic q true i h a b
  have symm (a b : V q) :
      A (CriticalDuhamel.Periodic.convection q true a b) =
        CriticalDuhamel.Periodic.convection q true (A a) (A b) := by
    change A ((1/2:ℝ) • (B a b+B b a)) =
      (1/2:ℝ) • (B (A a) (A b)+B (A b) (A a))
    rw [A.map_smul,A.map_add,adv,adv]
  have hc : 0 ≤ CriticalDuhamel.Periodic.constant true ν := by
    unfold CriticalDuhamel.Periodic.constant
    positivity
  exact CriticalGraphCovariance.signed M hT hν
    (CriticalDuhamel.Periodic.embedding q true hT hν) hc
    (CriticalDuhamel.Periodic.convection q true) A.toContinuousLinearMap
    (CriticalPhaseAction.space_multiplier M (Dir q i).q (Dir q i).meas (Dir q i).odd h)
    symm u v

/-- Physical nonlinear covariance on the actual global quadratic graph. -/
theorem product_covariant {ν : ℝ} (hν : 0 < ν)
    (i : Fin (q+2)) (h : ℝ) (u v : Coordinate q) :
    phase q i h (O4PeriodicGraph.product q hν u v) =
      O4PeriodicGraph.product q hν (phase q i h u) (phase q i h v) := by
  apply separated q
  intro n
  rw [restriction_phase, O4PeriodicGraph.product_restrict,
    O4PeriodicGraph.product_restrict, restriction_phase, restriction_phase]
  exact window_product_covariant q (horizon_pos n) hν i h _ _

theorem heat_covariant (i : Fin (q+2)) (h : ℝ) (a : V q) :
    phase q i h (O4PeriodicGraph.heat q a) = O4PeriodicGraph.heat q (space q i h a) := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · rfl
  · exact (time q i h).map_zero

/-- Iteration of the exact native lowering map gives the physical
relation between the critical and higher datum coefficients. -/
theorem tower_point (a : DataTower q) (m : ℕ) (k : Lattice (q+2)) :
    (a.val 0).val k = ((Real.sqrt ((model q).m k))⁻¹)^m • (a.val m).val k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e := congrArg (fun x : V q => x.val k) (a.property m).symm
    change (a.val m).val k = (J (model q) (a.val (m+1))).val k at e
    have h := Measure.ae_count_iff.mp
      (multiplier_ae (model q) (lower (model q)) (a.val (m+1))) k
    change (J (model q) (a.val (m+1))).val k =
      (Real.sqrt ((model q).m k))⁻¹ • (a.val (m+1)).val k at h
    calc
      _ = ((Real.sqrt ((model q).m k))⁻¹)^m • (a.val m).val k := ih
      _ = _ := by rw [e,h,smul_smul,pow_succ]

theorem datum_moment (a : DataTower q) (i : Fin (q+2)) (m : ℕ) :
    MemLp (fun k : Lattice (q+2) => (Dir q i).q k ^ m • (a.val 0).val k)
      2 (model q).μ := by
  apply (Lp.memLp (a.val m).val).norm.mono'
    (((Dir q i).meas.pow_const m).aestronglyMeasurable.smul (Lp.memLp (a.val 0).val).1)
  apply Filter.Eventually.of_forall
  intro k
  let b := Real.sqrt ((model q).m k)
  have hp : 0 < b := Real.sqrt_pos.mpr (zero_lt_one.trans_le ((model q).one_le k))
  have hb : |(Dir q i).q k| ≤ b :=
    ((Dir q i).bound k).trans ((CriticalMetric.physical (model q) false).bound k)
  change ‖(Dir q i).q k ^ m • (a.val 0).val k‖ ≤ ‖(a.val m).val k‖
  rw [tower_point q a m k,smul_smul,norm_smul,norm_mul,norm_pow,norm_pow]
  rw [Real.norm_eq_abs ((Dir q i).q k),Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  have he : |(Dir q i).q k| * b⁻¹ ≤ 1 := by
    exact (mul_le_mul_of_nonneg_right hb (inv_nonneg.mpr hp.le)).trans_eq
      (mul_inv_cancel₀ hp.ne')
  change (|(Dir q i).q k|^m * (b⁻¹)^m)*‖(a.val m).val k‖ ≤ _
  rw [← mul_pow]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by positivity) he)

theorem datum_orbit_smooth (a : DataTower q) (i : Fin (q+2)) (m : ℕ) :
    ContDiff ℝ m (fun h => space q i h (a.val 0)) :=
  GraphPhaseRegularity.translate_contDiff (model q)
    (Dir q i).q (Dir q i).meas (Dir q i).odd (a.val 0) m (datum_moment q a i m)

/-- The global critical inverse gives every order of physical translation
regularity at each already admitted smooth datum, without a separate
high-Sobolev nonlinear invertibility premise. -/
theorem GGH_PERIODIC_GLOBAL_ORBIT {ν : ℝ} (hν : 0 < ν)
    (a : DataTower q) (u : Coordinate q)
    (hit : criticalDuhamelGraph (O4PeriodicGraph.product q hν) u =
      O4PeriodicGraph.heat q (a.val 0)) (i : Fin (q+2)) (m : ℕ) :
    ContDiffAt ℝ m (fun h => phase q i h u) 0 := by
  apply GraphTranslation.orbitRegularity (O4PeriodicGraph.product q hν)
    (O4PeriodicGraph.heat q) u (a.val 0) hit
    (O4PeriodicAtlas.linearEquiv q hν u) (fun _ => rfl)
    (fun h => phase q i h) (fun h => space q i h)
    (phase_zero q i u) (space_zero q i (a.val 0))
    (phase_continuous q i u).continuousAt
    _ (fun h => heat_covariant q i h (a.val 0)) m (datum_orbit_smooth q a i m).contDiffAt
  intro h
  rw [← product_covariant q hν i h, map_sub]

/-- At the selected physical solution chart, this is actual orbit
regularity of that trajectory, not existence of another trajectory. -/
theorem chart_orbit {ν : ℝ} (hν : 0 < ν) (a : DataTower q)
    (ha : a.val 0 ∈ O4PeriodicAtlas.admitted q hν)
    (i : Fin (q+2)) (m : ℕ) :
    ContDiffAt ℝ m (fun h => phase q i h (O4PeriodicAtlas.chart q hν (a.val 0))) 0 :=
  GGH_PERIODIC_GLOBAL_ORBIT q hν a _ (O4PeriodicAtlas.chart_hit q hν ha) i m

/-- Unweighted native nested Bochner readout of the normalized force. -/
abbrev ForceField := Lp (Field (model q)) 2 halfMeasure

def readForce : Coordinate q →L[ℝ] ForceField q :=
  ((solenoidal (model q)).subtypeL.compLpL 2 halfMeasure).comp
    ((ContinuousLinearMap.snd ℝ (V q) (Force q)).comp
      (O4PeriodicAtlas.coordinates q).toContinuousLinearMap)

theorem readForce_ae (u : Coordinate q) :
    ⇑(readForce q u) =ᵐ[halfMeasure] fun t => (u.snd t).val :=
  (solenoidal (model q)).subtypeL.coeFn_compLp _

def frequency (i : Fin (q+2)) (k : Lattice (q+2)) : ℂ :=
  ((Dir q i).q k : ℂ)*Complex.I

theorem force_phase (u : Coordinate q) (i : Fin (q+2)) (h : ℝ) :
    ∀ᵐ t ∂halfMeasure, ⇑(readForce q (phase q i h u) t) =ᵐ[(model q).μ]
      fun k => Complex.exp ((h:ℂ)*frequency q i k) • (u.snd t).val k := by
  filter_upwards [readForce_ae q (phase q i h u),time_ae q i h u.snd] with t ht hs
  change readForce q (phase q i h u) t = (time q i h u.snd t).val at ht
  rw [ht,hs]
  exact GraphPhaseRegularity.translate_ae (model q)
    (Dir q i).q (Dir q i).meas (Dir q i).odd (u.snd t) h

/-- Keep the derivative representative in the entire half-line Bochner
space. This strengthens the native slice-moment extraction by retaining
its actual iterated derivative as the witness. -/
theorem nested_moment_derivative (u : Coordinate q)
    (i : Fin (q+2)) (m : ℕ)
    (smooth : ContDiffAt ℝ m (fun h => readForce q (phase q i h u)) 0) :
    ∀ᵐ t ∂halfMeasure,
      ⇑(iteratedDeriv m (fun h => readForce q (phase q i h u)) 0 t) =ᵐ[(model q).μ]
        fun k => (frequency q i k)^m • (u.snd t).val k := by
  let U := fun h => readForce q (phase q i h u)
  let k := frequency q i
  let v := fun t ξ => (u.snd t).val ξ
  obtain ⟨O,hO,hs⟩ := smooth.contDiffOn (m:=(m : WithTop ℕ∞)) le_rfl (by simp)
  let S := interior O
  have ho : IsOpen S := isOpen_interior
  have hm : (0 : ℝ) ∈ S := mem_interior_iff_mem_nhds.mpr hO
  have hsm := hs.mono (interior_subset (s:=O))
  let V := fun j => iteratedDerivWithin j U S
  have step (j : ℕ) (hj : j ≤ m) : ∀ h ∈ S, ∀ᵐ t ∂halfMeasure,
      ⇑(V j h t) =ᵐ[(model q).μ] fun ξ =>
        ((k ξ)^j * Complex.exp ((h:ℂ)*k ξ)) • v t ξ := by
    induction j with
    | zero => intro h _; simpa [V,U,k,v] using force_phase q u i h
    | succ j ih =>
      intro h hh
      have dj := hsm.differentiableOn_iteratedDerivWithin (m:=j)
        (by exact_mod_cast hj) ho.uniqueDiffOn h hh
      have hd : HasDerivAt (V j) (V (j+1) h) h := by
        change HasDerivAt (iteratedDerivWithin j U S) (iteratedDerivWithin (j+1) U S h) h
        rw [iteratedDerivWithin_succ]
        exact dj.hasDerivWithinAt.hasDerivAt (ho.mem_nhds hh)
      apply NestedFourierOrbits.derivativeRepresentative
        (g:=fun y t ξ => ((k ξ)^j * Complex.exp ((y:ℂ)*k ξ)) • v t ξ) hd
      · intro t ξ
        have de := (((Complex.hasDerivAt_exp ((h:ℂ)*k ξ)).comp (h:ℂ)
          ((hasDerivAt_id (h:ℂ)).mul_const (k ξ))).comp_ofReal.const_mul ((k ξ)^j)).smul_const (v t ξ)
        convert de using 1 <;> first | rfl | (congr 1; simp; ring)
      · filter_upwards [ho.mem_nhds hh] with y hy
        exact ih (Nat.le_of_succ_le hj) y hy
  have e : V m 0 = iteratedDeriv m U 0 :=
    iteratedDerivWithin_eq_iteratedDeriv ho.uniqueDiffOn smooth hm
  have hh := step m le_rfl 0 hm
  rw [e] at hh
  simpa [U,k,v] using hh

theorem GGH_PERIODIC_GLOBAL_FORCE_MOMENTS {ν : ℝ} (hν : 0 < ν)
    (a : DataTower q) (u : Coordinate q)
    (hit : criticalDuhamelGraph (O4PeriodicGraph.product q hν) u =
      O4PeriodicGraph.heat q (a.val 0)) (i : Fin (q+2)) (m : ℕ) :
    ∃ z : ForceField q, ∀ᵐ t ∂halfMeasure, ⇑(z t) =ᵐ[(model q).μ]
      fun k => (frequency q i k)^m • (u.snd t).val k :=
  ⟨iteratedDeriv m (fun h => readForce q (phase q i h u)) 0,
    nested_moment_derivative q u i m
      ((readForce q).contDiff.contDiffAt.comp 0
        (GGH_PERIODIC_GLOBAL_ORBIT q hν a u hit i m))⟩

#check @nested_moment_derivative
#check @product_covariant
#check @GGH_PERIODIC_GLOBAL_ORBIT
#check @chart_orbit
#check @GGH_PERIODIC_GLOBAL_FORCE_MOMENTS

end
end AttackOnStokes.Bridges.O4PeriodicGlobalOrbit
