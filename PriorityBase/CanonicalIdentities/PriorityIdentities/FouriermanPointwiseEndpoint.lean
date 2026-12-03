import PriorityIdentities.FouriermanMomentumIdentity

namespace Mejor.Fourierman
open MeasureTheory Set Filter FourierTransform UnitAddTorus
open scoped ENNReal FourierTransform Topology InnerProductSpace ContDiff BoundedContinuousFunction
noncomputable section
variable {d : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)
local notation "V" => EuclideanSpace ℂ (Fin d)
local notation "K" => Fin d → ℤ
local notation "T" => UnitAddTorus (Fin d)

/-- Physical unforced momentum and incompressibility on Euclidean
coordinates or the real cover of the unit torus. -/
def FouriermanPointwiseMomentum (ν : ℝ) (u : X → V) (p : X → ℂ) (ut : X → V) : Prop :=
  ∀ x : X, (∑ j, fouriermanPartial j u x j) = 0 ∧ ∀ i : Fin d,
    ut x i + (∑ j, u x j • fouriermanPartial j u x) i + fouriermanPartial i p x =
      ν • (∑ j, fouriermanPartial j (fouriermanPartial j u) x) i

/-- Two complex physical pressure representatives on the same velocity
slice and with the same acceleration differ by one spatial constant. -/
theorem FouriermanPointwiseMomentum.pressure_constant {ν : ℝ} {u ut : X → V} {p q : X → ℂ}
    (hp : FouriermanPointwiseMomentum ν u p ut) (hq : FouriermanPointwiseMomentum ν u q ut)
    (dp : Differentiable ℝ p) (dq : Differentiable ℝ q) (x : X) :
    p x - q x = p 0 - q 0 := by
  apply is_const_of_fderiv_eq_zero (dp.sub dq) _ x 0
  intro z
  rw [fderiv_sub (dp z) (dq z),sub_eq_zero]
  have hlin : (fderiv ℝ p z).toLinearMap = (fderiv ℝ q z).toLinearMap := by
    apply (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext
    intro i
    have eqn := add_left_cancel (((hp z).2 i).trans ((hq z).2 i).symm)
    change fderiv ℝ p z (EuclideanSpace.basisFun (Fin d) ℝ i) = fderiv ℝ q z (EuclideanSpace.basisFun (Fin d) ℝ i)
    rw [EuclideanSpace.basisFun_apply]
    exact eqn
  exact ContinuousLinearMap.ext (fun y => DFunLike.congr_fun hlin y)

/-- On an open velocity overlap, pointwise momentum fixes the same
normalized pressure on both the torus and the whole space. The latter
uses the probability measure concentrated at the origin. -/
theorem fourierman_pointwise_pressure_overlap {Ω : Type*} [MeasurableSpace Ω] (π : X → Ω)
    (hπ : Function.Surjective π) (γ : Measure Ω) [IsProbabilityMeasure γ] {ν : ℝ} {I : Set ℝ} (hI : IsOpen I)
    (U V₀ Ut Vt : ℝ → Ω → V) (P Q : ℝ → Ω → ℂ)
    (agree : ∀ t ∈ I, U t = V₀ t)
    (hU : ∀ t ∈ I, ∀ z, HasDerivAt (fun r => U r z) (Ut t z) t)
    (hV : ∀ t ∈ I, ∀ z, HasDerivAt (fun r => V₀ r z) (Vt t z) t)
    (mU : ∀ t ∈ I, FouriermanPointwiseMomentum ν (U t ∘ π) (P t ∘ π) (Ut t ∘ π))
    (mV : ∀ t ∈ I, FouriermanPointwiseMomentum ν (V₀ t ∘ π) (Q t ∘ π) (Vt t ∘ π))
    (dp : ∀ t ∈ I, Differentiable ℝ (P t ∘ π)) (dq : ∀ t ∈ I, Differentiable ℝ (Q t ∘ π))
    (ip : ∀ t ∈ I, Integrable (P t) γ) (iq : ∀ t ∈ I, Integrable (Q t) γ)
    (np : ∀ t ∈ I, (∫ z, P t z ∂γ) = 0) (nq : ∀ t ∈ I, (∫ z, Q t z ∂γ) = 0) :
    ∀ t ∈ I, P t = Q t := by
  intro t ht
  have accel : Ut t = Vt t := by
    funext z
    have e : (fun r => V₀ r z) =ᶠ[𝓝 t] (fun r => U r z) := by
      filter_upwards [hI.mem_nhds ht] with r hr
      exact congrFun (agree r hr).symm z
    exact ((hU t ht z).congr_of_eventuallyEq e).unique (hV t ht z)
  have link := mU t ht
  rw [agree t ht,accel] at link
  let c := P t (π 0) - Q t (π 0)
  have diff (z : Ω) : P t z - Q t z = c := by
    obtain ⟨x,rfl⟩ := hπ z
    exact link.pressure_constant (mV t ht) (dp t ht) (dq t ht) x
  have hc : c = 0 := by
    have eqn := integral_congr_ae (μ := γ) (Eventually.of_forall diff)
    rw [integral_sub (ip t ht) (iq t ht),np t ht,nq t ht,sub_zero,integral_const] at eqn
    simpa using eqn.symm
  funext z
  exact sub_eq_zero.mp ((diff z).trans hc)

private theorem restart_equation {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableNeg G] (μ : Measure G) [SFinite μ] [μ.IsAddRightInvariant]
    (freq : G → X) (hm : Measurable freq) (hsub : ∀ x y, freq (x-y) = freq x - freq y)
    {ν h : ℝ} (hν : 0 < ν) (hh : 0 ≤ h) (f : G → V) (A U : FouriermanPath h (Lp V 1 μ))
    (hf : ∀ᵐ ξ ∂μ, (ℂ ∙ fouriermanWave (freq ξ).ofLp)ᗮ.starProjection (f ξ) = f ξ)
    (hfree : ∀ r : Ioc (0:ℝ) h, ⇑(A r) =ᵐ[μ] fun ξ => r.val^(1/4:ℝ) •
      (Real.exp (-(ν*r*‖fouriermanWave (freq ξ).ofLp‖^2)) • f ξ))
    (hfix : U = A - fouriermanPathDuhamel μ (fun ξ => fouriermanWave (freq ξ).ofLp)
      (by unfold fouriermanWave; fun_prop) hν hh U U)
    (t : Ioc (0:ℝ) h) (R : Lp V 1 μ)
    (rate : ⇑R =ᵐ[μ] fouriermanMomentumRate μ (fun ξ => fouriermanWave (freq ξ).ofLp) ν (fouriermanUnweight U t.val))
    (c : ℂ) :
    let F := fouriermanUnweight U t.val
    let P := fouriermanPressureAmplitude μ (fun ξ => fouriermanWave (freq ξ).ofLp) F F
    FouriermanPointwiseMomentum ν (fouriermanSynthesis μ freq (⇑F))
      (fun z => fouriermanSynthesis μ freq P z - c) (fouriermanSynthesis μ freq (⇑R)) := by
  intro F P x
  have H := fourierman_velocity_pressure_moments μ freq hm hsub hν hh f A U hfree hfix t
  apply fourierman_synthesis_momentum μ freq hm hsub F R rate (fun n => (H n).1) (fun n => (H n).2) _ c x
  filter_upwards [fourierman_mild_solenoidal μ _ (by unfold fouriermanWave; fun_prop) hν hh f hf A U hfree hfix t] with ξ he
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (Submodule.starProjection_eq_self_iff.mp he)

private theorem euclidean_readout {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (F : X → E) :
    fouriermanSynthesis volume (id : X → X) F = 𝓕⁻ F := funext (fun x => (Real.fourierInv_eq F x).symm)

/-- A whole-space continuation across a cutoff in the spatial sup norm
with the pointwise equations and the origin-normalized pressure. -/
def FouriermanEuclideanPointwiseContinuation (u : ℝ → X → V) (s cap h ν : ℝ) : Prop :=
    ∃ (W Ut : ℝ → X →ᵇ V) (P : ℝ → X → ℂ),
      FouriermanUniformTrace (fun z : X →ᵇ V => ⇑z) u s cap h W ∧
      ContinuousOn Ut (Ioc s (s+h)) ∧ ∀ t ∈ Ioo s (s+h),
        HasDerivAt W (Ut t) t ∧ ContDiff ℝ ∞ (⇑(W t)) ∧ ContDiff ℝ ∞ (P t) ∧ P t 0 = 0 ∧
          FouriermanPointwiseMomentum ν (⇑(W t)) (P t) (⇑(Ut t))

/-- On the solenoidal Euclidean front, reconstructed velocity and
origin-normalized pressure solve the ordinary physical momentum equation
at every interior time across the former cap. -/
theorem fourierman_euclidean_pointwise_endpoint {s cap h ν M : ℝ} (hs : s < cap) (hh : cap-s < h)
    (hν : 0 < ν) (hh₀ : 0 ≤ h) (f : X → V) (u : ℝ → X → V)
    (hf : ∀ᵐ ξ ∂volume, (ℂ ∙ fouriermanWave ξ.ofLp)ᗮ.starProjection (f ξ) = f ξ)
    (matchH : FouriermanMatchedRestart volume (fun ξ : X => fouriermanWave ξ.ofLp)
      (by unfold fouriermanWave; fun_prop) f hν M h (cap-s) hh₀
      (fun r F => 𝓕⁻ (F : X → V) = u (s+r) ∧ ∀ x, ‖u (s+r) x‖ ≤ r^(-(1/4:ℝ)) * (2*M))) :
    FouriermanEuclideanPointwiseContinuation u s cap h ν := by
  obtain ⟨A,U,_,_,HA,Hfix,trace⟩ := fourierman_euclidean_uniform_trace hs hh hν hh₀ f u matchH
  obtain ⟨R,hR,rate,hd⟩ := fourierman_euclidean_physical_evolution hν hh₀ f A U HA Hfix
  let F := fun t => fouriermanUnweight U (t-s)
  let a := fun t => fouriermanPressureAmplitude volume (fun ξ : X => fouriermanWave ξ.ofLp) (F t) (F t)
  let S := Real.Lp.fourierTransformInvCLM X V
  refine ⟨fun t => S (F t),fun t => S (R (t-s)),fun t x => 𝓕⁻ (a t) x - 𝓕⁻ (a t) 0,trace,
    hR.comp (continuous_id.sub continuous_const).continuousOn (fun t ht => ⟨sub_pos.mpr ht.1,by linarith [ht.2]⟩),?_⟩
  intro t ht
  have hr : t-s ∈ Ioo 0 h := ⟨sub_pos.mpr ht.1,by linarith [ht.2]⟩
  let r : Ioc (0:ℝ) h := ⟨t-s,hr.1,hr.2.le⟩
  refine ⟨(hd (t-s) hr).comp_sub_const t s,?_,fourierman_euclidean_pressure_spatial_smooth hν hh₀ f A U HA Hfix r,sub_self _,?_⟩
  · simpa only [S,F,r,Real.Lp.fourierTransformInvCLM_apply,Real.Lp.coe_fourierTransformInv] using
      fourierman_euclidean_spatial_smooth hν hh₀ f A U HA Hfix r
  · have eqn := restart_equation volume (id : X → X) measurable_id (fun _ _ => rfl) hν hh₀ f A U hf HA Hfix r
      (R (t-s)) (rate _ r.property) (𝓕⁻ (a t) 0)
    simpa only [euclidean_readout,S,Real.Lp.fourierTransformInvCLM_apply,Real.Lp.coe_fourierTransformInv,F,a,r,id_eq] using eqn

/-- A finite time budget on the Euclidean physical front gives a
pointwise continuation of that very velocity past the cap. -/
theorem fourierman_euclidean_finite_budget_pointwise [NeZero d] {cap a ν : ℝ} (hcap : 0 < cap)
    (ha : a < cap) (hν : 0 < ν) (u : ℝ → X → V) (hu : ∀ t, MemLp (u t) 2 volume)
    (front : ∀ s ∈ Ioo 0 cap, ∀ b ∈ Ioo 0 (cap-s), ∃ v : FouriermanEuclideanFront d ν b,
      v.velocity = fun r => u (s+r))
    (R : ℕ → ℝ → X → V) (hbase : R 0 = u) (hR : ∀ n t, MemLp (R n t) 2 volume)
    (hstep : ∀ n < d+1, ∀ t ∈ Ioo 0 cap, FouriermanEuclideanResolventStep (R n t) (R (n+1) t))
    (htop : ContinuousOn (fun s => (hR (d+1) s).toLp _) (Ioo 0 cap))
    (hbudget : fouriermanTimeBudget volume (fun ξ : X => ‖ξ‖^(d-1))
      (fun t => ⇑(𝓕 ((hu t).toLp _) : Lp V 2 volume)) cap < (⊤ : ℝ≥0∞)) :
    ∃ s ∈ Ioo (max 0 a) cap, ∃ h : ℝ, 2*(cap-s) < h ∧ FouriermanEuclideanPointwiseContinuation u s cap h ν := by
  obtain ⟨s,hs,cross,matchH⟩ := fourierman_euclidean_matched_past_endpoint hcap ha hν u hu front R hbase hR hstep htop hbudget
  have hs₀ : s ∈ Ioo 0 cap := ⟨(le_max_left _ _).trans_lt hs.1,hs.2⟩
  let b := (cap-s)/2
  have hb : b ∈ Ioo 0 (cap-s) := by dsimp [b]; constructor <;> linarith [hs.2]
  obtain ⟨v,hv⟩ := front s hs₀ b hb
  have vel : v.velocity 0 = u s := by simpa only [add_zero] using congrFun hv 0
  have hz : (0:ℝ) ∈ Icc 0 b := ⟨le_rfl,hb.1.le⟩
  have hd := (v.smoothVelocity 0 hz).differentiable (by decide)
  have diagonal (j : Fin d) : MemLp (fun x => fderiv ℝ (fun y => v.velocity 0 y j) x (EuclideanSpace.single j 1)) 2 volume := by
    let e : X := EuclideanSpace.single j 1
    let L := (PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin d => ℂ) j).restrictScalars ℝ
    have hm := (v.firstL2 0 hz).continuousLinearMap_comp (ContinuousLinearMap.apply ℝ V e)
    apply (hm.continuousLinearMap_comp L).ae_eq
    filter_upwards with x
    exact (congrArg (fun df : X →L[ℝ] ℂ => df e) ((L.hasFDerivAt.comp x (hd x).hasFDerivAt).fderiv)).symm
  have sol := v.divergence 0 hz
  rw [vel] at hd diagonal sol
  exact ⟨s,hs,_,cross,fourierman_euclidean_pointwise_endpoint hs.2 (by linarith [hs.2]) hν _
    _ u (fourierman_euclidean_solenoidal _ (hu s) hd diagonal sol) matchH⟩

private def lattice (k : K) : X := WithLp.toLp 2 (fun j => (k j : ℝ))
private def cover (x : X) : T := fun j => (x j : UnitAddCircle)

private theorem torus_readout {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : K → E} (hF : Integrable F Measure.count) (x : X) :
    fouriermanSynthesis Measure.count lattice F x = ∑' k : K, mFourier k (cover x) • F k := by
  have hi := fourierman_phase_integrable Measure.count lattice (measurable_of_countable _) hF x
  rw [fouriermanSynthesis,integral_countable hi]
  simp only [Measure.real_def,Measure.count_singleton,ENNReal.toReal_one,one_smul,Circle.smul_def,
    lattice,fourierman_lattice_character]
  rfl

private theorem torus_synthesis (F : Lp V 1 (Measure.count : Measure K)) :
    fouriermanSynthesis Measure.count lattice (⇑F) = fun x => fouriermanPeriodicSynthesis F (cover x) := by
  funext x
  rw [torus_readout (L1.integrable_coeFn F)]
  exact (fourierman_periodic_synthesis_hasSum F _).tsum_eq

section Periodic
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- A periodic continuation across a cutoff with its pointwise equations
on the real cover and its Haar-normalized pressure. -/
def FouriermanPeriodicPointwiseContinuation (u : ℝ → C(T,V)) (s cap h ν : ℝ) : Prop :=
    ∃ W Ut : ℝ → C(T,V), ∃ P : ℝ → C(T,ℂ),
      FouriermanUniformTrace (fun z : C(T,V) => ⇑z) (fun t => ⇑(u t)) s cap h W ∧
      ContinuousOn Ut (Ioc s (s+h)) ∧ ∀ t ∈ Ioo s (s+h),
        HasDerivAt W (Ut t) t ∧ ContDiff ℝ ∞ (fun x : X => W t (fun j => (x j : UnitAddCircle))) ∧
          ContDiff ℝ ∞ (fun x : X => P t (fun j => (x j : UnitAddCircle))) ∧ (∫ z, P t z) = 0 ∧
          FouriermanPointwiseMomentum ν (fun x => W t (fun j => (x j : UnitAddCircle)))
            (fun x => P t (fun j => (x j : UnitAddCircle))) (fun x => Ut t (fun j => (x j : UnitAddCircle)))

/-- On the solenoidal torus front the actual periodic velocity and
Haar-mean-zero pressure solve pointwise momentum on the real cover,
including at the former cap. -/
theorem fourierman_periodic_pointwise_endpoint {s cap h ν M : ℝ} (hs : s < cap) (hh : cap-s < h)
    (hν : 0 < ν) (hh₀ : 0 ≤ h) (f : K → V) (u : ℝ → C(T,V))
    (hf : ∀ k, (ℂ ∙ fouriermanWave (fun j => (k j : ℝ)))ᗮ.starProjection (f k) = f k)
    (matchH : FouriermanMatchedRestart Measure.count (fun k : K => fouriermanWave (fun j => (k j : ℝ)))
      (measurable_of_countable _) f hν M h (cap-s) hh₀
      (fun r F => (∀ x : T, HasSum (fun k : K => mFourier k x • F k) (u (s+r) x)) ∧
        ‖u (s+r)‖ ≤ r^(-(1/4:ℝ)) * (2*M))) :
    FouriermanPeriodicPointwiseContinuation u s cap h ν := by
  obtain ⟨A,U,_,_,HA,Hfix,trace⟩ := fourierman_periodic_uniform_trace hs hh hν hh₀ f u matchH
  obtain ⟨R,hR,rate,hd⟩ := fourierman_periodic_physical_evolution hν hh₀ f A U HA Hfix
  let F := fun t => fouriermanUnweight U (t-s)
  let wave := fun k : K => fouriermanWave (fun j => (k j : ℝ))
  let a := fun t => fouriermanPressureAmplitude Measure.count wave (F t) (F t)
  choose P c hmean hsum using (fun t : ℝ => fourierman_periodic_pressure_readout (F t) (F t))
  refine ⟨fun t => fouriermanPeriodicSynthesis (F t),fun t => fouriermanPeriodicSynthesis (R (t-s)),P,trace,
    hR.comp (continuous_id.sub continuous_const).continuousOn (fun t ht => ⟨sub_pos.mpr ht.1,by linarith [ht.2]⟩),?_⟩
  intro t ht
  have hr : t-s ∈ Ioo 0 h := ⟨sub_pos.mpr ht.1,by linarith [ht.2]⟩
  let r : Ioc (0:ℝ) h := ⟨t-s,hr.1,hr.2.le⟩
  refine ⟨(hd (t-s) hr).comp_sub_const t s,fourierman_periodic_spatial_smooth hν hh₀ f A U HA Hfix r,
    fourierman_periodic_pressure_spatial_smooth hν hh₀ f A U HA Hfix r _ _ (hsum t),hmean t,?_⟩
  have hsubl (x y : K) : lattice (x-y) = lattice x - lattice y := by
    ext j
    change ((x j - y j : ℤ) : ℝ) = (x j : ℝ) - (y j : ℝ)
    exact Int.cast_sub _ _
  have eqn := restart_equation Measure.count lattice (measurable_of_countable _) hsubl hν hh₀ f A U
    (Eventually.of_forall hf) HA Hfix r (R (t-s)) (rate _ r.property) (c t)
  have hi := (fourierman_pressure_L1 Measure.count wave (measurable_of_countable _) (F t) (F t)).1
  have pg (x : X) : fouriermanSynthesis Measure.count lattice (a t) x - c t = P t (cover x) := by
    rw [torus_readout hi,(hsum t (cover x)).tsum_eq,add_sub_cancel_right]
  change FouriermanPointwiseMomentum ν (fouriermanSynthesis Measure.count lattice (⇑(F t)))
    (fun z => fouriermanSynthesis Measure.count lattice (a t) z - c t) (fouriermanSynthesis Measure.count lattice (⇑(R (t-s)))) at eqn
  simp only [torus_synthesis,pg] at eqn
  exact eqn
/-- A finite time budget on the periodic physical front produces the
same-velocity pointwise continuation past its cap. -/
theorem fourierman_periodic_finite_budget_pointwise [NeZero d] {cap a ν : ℝ} (hcap : 0 < cap)
    (ha : a < cap) (hν : 0 < ν)
    (u ut : ℝ → C(T, V)) (p : ℝ → C(T, ℂ)) (g : ℝ → C(T, V)) (Du DDu : ℝ → Fin d → C(T, V))
    (R : ℕ → ℝ → C(T, V)) (hR : R 0 = u)
    (hstep : ∀ n < (d-1)+2, ∀ t ∈ Ioo 0 cap, FouriermanTorusResolventStep (R n t) (R (n+1) t))
    (htop : ContinuousOn (R ((d-1)+2)) (Ioo 0 cap))
    (htime : ∀ t ∈ Ioo 0 cap, HasDerivAt u (ut t) t)
    (hN : ContinuousOn (fun t => fouriermanTorusAdvection (u t) (Du t)) (Ioo 0 cap))
    (hDu : ∀ t ∈ Ioo 0 cap, ∀ j, FouriermanTorusPartial (u t) (Du t j) j)
    (hDDu : ∀ t ∈ Ioo 0 cap, ∀ j, FouriermanTorusPartial (Du t j) (DDu t j) j)
    (hsol : ∀ t ∈ Ioo 0 cap, ∀ x : T, ∑ j, Du t j x j = 0)
    (hg : ∀ t ∈ Ioo 0 cap, ∀ j : Fin d, FouriermanTorusPartial (p t)
      ⟨fun x => g t x j, (PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin d => ℂ) j).continuous.comp (g t).continuous⟩ j)
    (hm : ∀ t ∈ Ioo 0 cap, ∀ x, ut t x + (∑ j, (u t x j) • Du t j x) + g t x = ν • ∑ j, DDu t j x)
    (hzero : ∀ t ∈ Ioo 0 cap, mFourierCoeff (u t : T → V) 0 = 0)
    (hbudget : fouriermanTimeBudget Measure.count (fun k : K => fouriermanLatticeLength k ^ (d-1))
      (fun t => mFourierCoeff (u t : T → V)) cap < (⊤ : ℝ≥0∞)) :
    ∃ s ∈ Ioo (max 0 a) cap, ∃ h : ℝ, 2*(cap-s) < h ∧ FouriermanPeriodicPointwiseContinuation u s cap h ν := by
  obtain ⟨s,hs,cross,matchH⟩ := fourierman_periodic_matched_past_endpoint hcap ha hν u ut p g Du DDu R hR hstep htop
    htime hN hDu hDDu hsol hg hm hzero hbudget
  have hs₀ : s ∈ Ioo 0 cap := ⟨(le_max_left _ _).trans_lt hs.1,hs.2⟩
  exact ⟨s,hs,_,cross,fourierman_periodic_pointwise_endpoint hs.2 (by linarith [hs.2]) hν _
    _ u (fourierman_periodic_solenoidal _ _ (hDu s hs₀) (hsol s hs₀)) matchH⟩

end Periodic
end
end Mejor.Fourierman

#print axioms Mejor.Fourierman.fourierman_euclidean_pointwise_endpoint
#print axioms Mejor.Fourierman.fourierman_periodic_pointwise_endpoint

#print axioms Mejor.Fourierman.fourierman_pointwise_pressure_overlap

#print axioms Mejor.Fourierman.fourierman_euclidean_finite_budget_pointwise
#print axioms Mejor.Fourierman.fourierman_periodic_finite_budget_pointwise
