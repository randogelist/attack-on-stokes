import PriorityIdentities.FouriermanStrongEvolution
import PriorityIdentities.FouriermanPressure
import PriorityIdentities.FouriermanSpatialRegularity

namespace Mejor.Fourierman
open MeasureTheory Set Filter FourierTransform UnitAddTorus
open scoped ContDiff ENNReal FourierTransform Topology InnerProductSpace BoundedContinuousFunction
noncomputable section
variable {d : ℕ}
local notation "V" => EuclideanSpace ℂ (Fin d)
local notation "X" => EuclideanSpace ℝ (Fin d)
local notation "K" => Fin d → ℤ
local notation "T" => UnitAddTorus (Fin d)

section PeriodicSynthesis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The periodic synthesis of the measured restart, as a bounded linear
operator from lattice Wiener amplitudes to continuous periodic fields. -/
def fouriermanPeriodicSynthesisCLM : Lp E 1 (Measure.count : Measure K) →L[ℂ] C(T,E) := by
  let L : Lp E 1 (Measure.count : Measure K) →ₗ[ℂ] C(T,E) :=
    { toFun := fouriermanPeriodicSynthesis
      map_add' := by
        intro F H
        ext x
        apply (fourierman_periodic_synthesis_hasSum (F+H) x).unique
        apply ((fourierman_periodic_synthesis_hasSum F x).add (fourierman_periodic_synthesis_hasSum H x)).congr_fun
        intro k
        rw [Measure.ae_count_iff.mp (Lp.coeFn_add F H) k,Pi.add_apply,smul_add]
      map_smul' := by
        intro c F
        apply ContinuousMap.ext
        intro x
        apply (fourierman_periodic_synthesis_hasSum (c • F) x).unique
        apply ((fourierman_periodic_synthesis_hasSum F x).const_smul c).congr_fun
        intro k
        rw [Measure.ae_count_iff.mp (Lp.coeFn_smul c F) k,Pi.smul_apply,smul_comm] }
  apply L.mkContinuous 1
  intro F
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg F)).mpr
  intro x
  have H := fourierman_periodic_synthesis_hasSum F x
  have hnorm := (L1.integrable_coeFn F).norm
  rw [L1.norm_eq_integral_norm,integral_countable hnorm]
  simp only [Measure.real_def,Measure.count_singleton,ENNReal.toReal_one,one_smul]
  apply HasSum.norm_le_of_bounded H (integrable_count_iff.mp (L1.integrable_coeFn F)).hasSum
  intro k
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) ((mFourier k).norm_coe_le_norm x |>.trans_eq mFourier_norm)

end PeriodicSynthesis

section FourierEquation
variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    (μ : Measure G) [SFinite μ] [μ.IsAddRightInvariant] (wave : G → EuclideanSpace ℂ (Fin d)) (hw : Measurable wave)

/-- The complete conservative momentum amplitude. The scalar in the last
term is the same pressure used by the normalized physical readouts. -/
def fouriermanMomentumRate (ν : ℝ) (F : Lp V 1 μ) (ξ : G) : V :=
  (-(ν*‖wave ξ‖^2)) • F ξ -
    ((∫ y, (Complex.I * inner ℂ (wave ξ) (F y)) • F (ξ-y) ∂μ) +
     (Complex.I * fouriermanPressureAmplitude μ wave F F ξ) • wave ξ)

include hw in
/-- The conservative and normalized-pressure formula is the projected bare convection. -/
theorem fourierman_bare_pressure_split (F : Lp V 1 μ) :
    fouriermanBareConvection μ wave F F =ᵐ[μ] fun ξ =>
      (∫ y, (Complex.I * inner ℂ (wave ξ) (F y)) • F (ξ-y) ∂μ) +
        (Complex.I * fouriermanPressureAmplitude μ wave F F ξ) • wave ξ := by
  filter_upwards [fourierman_heatL1Bilinear_ae μ wave hw 1 zero_lt_one F F,
    fourierman_convection_pressure_split μ wave hw F F zero_lt_one] with ξ h₁ h₂
  rw [h₁,fouriermanProjectedHeatConvolution,integral_smul] at h₂
  exact (smul_right_injective _ (Real.exp_ne_zero _)) h₂

private theorem physical_rate {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : Lp V 1 μ →L[ℝ] Y) (hsub : ∀ x y, ‖wave x‖ ≤ ‖wave y‖ + ‖wave (x-y)‖)
    {ν h : ℝ} (hν : 0 < ν) (hh : 0 ≤ h) (f : G → V) (A U : FouriermanPath h (Lp V 1 μ))
    (hfree : ∀ r : Ioc (0:ℝ) h, ⇑(A r) =ᵐ[μ] fun ξ => r.val^(1/4:ℝ) • (Real.exp (-(ν*r*‖wave ξ‖^2)) • f ξ))
    (hfix : U = A - fouriermanPathDuhamel μ wave hw hν hh U U) :
    let F := fouriermanUnweight U
    ∃ R : ℝ → Lp V 1 μ, ContinuousOn (fun t => S (R t)) (Ioc 0 h) ∧
      (∀ t ∈ Ioc 0 h, ⇑(R t) =ᵐ[μ] fouriermanMomentumRate μ wave ν (F t)) ∧
      ∀ t ∈ Ioo 0 h, HasDerivAt (fun r => S (F r)) (S (R t)) t := by
  intro F
  obtain ⟨Z,D,hZ,hD,he,hd⟩ := fourierman_mild_strong_evolution μ wave hw hsub hν hh f A U hfree hfix
  refine ⟨fun t => Z t - D t,S.continuous.comp_continuousOn (hZ.sub hD),?_,fun t ht =>
    S.hasFDerivAt.comp_hasDerivAt t (hd t ht)⟩
  intro t ht
  filter_upwards [Lp.coeFn_sub (Z t) (D t),(he t ht).1,(he t ht).2,fourierman_bare_pressure_split μ wave hw (F t)]
    with ξ hr hz hd hp
  rw [hr,Pi.sub_apply,hz,hd,hp]
  rfl
end FourierEquation

private theorem wave_diff {G : Type*} [Sub G] (v : G → V) (hv : ∀ x y, v (x-y) = v x - v y) (x y : G) :
    ‖v x‖ ≤ ‖v y‖ + ‖v (x-y)‖ := by
  rw [hv,add_comm]
  simpa only [sub_add_cancel] using norm_add_le (v x-v y) (v y)

/-- Along the whole-space restart the physical velocity is differentiable
in the spatial sup norm with the conservative momentum amplitude as rate. -/
theorem fourierman_euclidean_physical_evolution {ν h : ℝ} (hν : 0 < ν) (hh : 0 ≤ h)
    (f : X → V) (A U : FouriermanPath h (Lp V 1 (volume : Measure X)))
    (hfree : ∀ r : Ioc (0:ℝ) h, ⇑(A r) =ᵐ[volume] fun ξ => r.val^(1/4:ℝ) •
      (Real.exp (-(ν*r*‖fouriermanWave ξ.ofLp‖^2)) • f ξ))
    (hfix : U = A - fouriermanPathDuhamel volume (fun ξ : X => fouriermanWave ξ.ofLp)
      (by unfold fouriermanWave; fun_prop) hν hh U U) :
    let F := fouriermanUnweight U
    let S := Real.Lp.fourierTransformInvCLM X V
    ∃ R : ℝ → Lp V 1 (volume : Measure X), ContinuousOn (fun t => S (R t)) (Ioc 0 h) ∧
      (∀ t ∈ Ioc 0 h, ⇑(R t) =ᵐ[volume] fouriermanMomentumRate volume (fun ξ : X => fouriermanWave ξ.ofLp) ν (F t)) ∧
      ∀ t ∈ Ioo 0 h, HasDerivAt (fun r => S (F r)) (S (R t)) t := by
  intro F S
  apply physical_rate volume _ (by unfold fouriermanWave; fun_prop) (S.restrictScalars ℝ) _ hν hh f A U hfree hfix
  apply wave_diff
  intro x y
  ext j
  simp [fouriermanWave,PiLp.sub_apply,PiLp.smul_apply,smul_sub]

/-- The same differentiability in the spatial sup norm holds for the
actual periodic Fourier series, with the Haar-normalized pressure amplitude. -/
theorem fourierman_periodic_physical_evolution {ν h : ℝ} (hν : 0 < ν) (hh : 0 ≤ h)
    (f : K → V) (A U : FouriermanPath h (Lp V 1 (Measure.count : Measure K)))
    (hfree : ∀ r : Ioc (0:ℝ) h, ⇑(A r) =ᵐ[Measure.count] fun k => r.val^(1/4:ℝ) •
      (Real.exp (-(ν*r*‖fouriermanWave (fun j => (k j : ℝ))‖^2)) • f k))
    (hfix : U = A - fouriermanPathDuhamel Measure.count (fun k : K => fouriermanWave (fun j => (k j : ℝ)))
      (measurable_of_countable _) hν hh U U) :
    let F := fouriermanUnweight U
    let S := fouriermanPeriodicSynthesis (E := V) (d := d)
    ∃ R : ℝ → Lp V 1 (Measure.count : Measure K), ContinuousOn (fun t => S (R t)) (Ioc 0 h) ∧
      (∀ t ∈ Ioc 0 h, ⇑(R t) =ᵐ[Measure.count] fouriermanMomentumRate Measure.count
        (fun k : K => fouriermanWave (fun j => (k j : ℝ))) ν (F t)) ∧
      ∀ t ∈ Ioo 0 h, HasDerivAt (fun r => S (F r)) (S (R t)) t := by
  intro F S
  apply physical_rate Measure.count _ (measurable_of_countable _) (fouriermanPeriodicSynthesisCLM.restrictScalars ℝ) _ hν hh f A U hfree hfix
  apply wave_diff
  intro x y
  ext j
  simp [fouriermanWave,PiLp.smul_apply,PiLp.sub_apply,smul_sub]

/-- A matched whole-space restart crosses the old endpoint with a
sup-norm time derivative and spatially smooth velocity and origin-gauge
pressure, all reconstructed from the same orbit. -/
theorem fourierman_euclidean_regular_endpoint {s cap h ν M : ℝ} (hs : s < cap) (hh : cap-s < h)
    (hν : 0 < ν) (hh₀ : 0 ≤ h) (f : X → V) (u : ℝ → X → V)
    (matchH : FouriermanMatchedRestart volume (fun ξ : X => fouriermanWave ξ.ofLp)
      (by unfold fouriermanWave; fun_prop) f hν M h (cap-s) hh₀
      (fun r F => 𝓕⁻ (F : X → V) = u (s+r) ∧ ∀ x, ‖u (s+r) x‖ ≤ r^(-(1/4:ℝ)) * (2*M))) :
    let S := Real.Lp.fourierTransformInvCLM X V
    let wave := fun ξ : X => fouriermanWave ξ.ofLp
    ∃ U : FouriermanPath h (Lp V 1 (volume : Measure X)), ∃ R : ℝ → Lp V 1 (volume : Measure X),
      let F := fun t => fouriermanUnweight U (t-s)
      let W := fun t => S (F t)
      FouriermanUniformTrace (fun z : X →ᵇ V => ⇑z) u s cap h W ∧
      ContinuousOn (fun t => S (R (t-s))) (Ioc s (s+h)) ∧
      (∀ t ∈ Ioo s (s+h), HasDerivAt W (S (R (t-s))) t) ∧
      ∀ t ∈ Ioc s (s+h), (⇑(R (t-s)) =ᵐ[volume] fouriermanMomentumRate volume wave ν (F t)) ∧
        ContDiff ℝ ∞ (⇑(W t)) ∧
        let a := fouriermanPressureAmplitude volume wave (F t) (F t)
        ContDiff ℝ ∞ (fun x : X => 𝓕⁻ a x - 𝓕⁻ a 0) := by
  intro S wave
  obtain ⟨A,U,_,_,hfree,hfix,trace⟩ := fourierman_euclidean_uniform_trace hs hh hν hh₀ f u matchH
  obtain ⟨R,hR,rate,hd⟩ := fourierman_euclidean_physical_evolution hν hh₀ f A U hfree hfix
  refine ⟨U,R,trace,hR.comp (continuous_id.sub continuous_const).continuousOn
    (fun t ht => ⟨sub_pos.mpr ht.1,by linarith [ht.2]⟩),?_,?_⟩
  · intro t ht
    exact (hd (t-s) ⟨sub_pos.mpr ht.1,by linarith [ht.2]⟩).comp_sub_const t s
  · intro t ht
    let r : Ioc (0:ℝ) h := ⟨t-s,sub_pos.mpr ht.1,by linarith [ht.2]⟩
    refine ⟨rate _ r.property,?_,fourierman_euclidean_pressure_spatial_smooth hν hh₀ f A U hfree hfix r⟩
    simpa only [S,r,Real.Lp.fourierTransformInvCLM_apply,Real.Lp.coe_fourierTransformInv] using
      fourierman_euclidean_spatial_smooth hν hh₀ f A U hfree hfix r

/-- The periodic front has the same regular endpoint continuation on its
real spatial cover. Any Haar-normalized pressure readout of that orbit
has the asserted spatial smoothness. -/
theorem fourierman_periodic_regular_endpoint {s cap h ν M : ℝ} (hs : s < cap) (hh : cap-s < h)
    (hν : 0 < ν) (hh₀ : 0 ≤ h) (f : K → V) (u : ℝ → C(T,V))
    (matchH : FouriermanMatchedRestart Measure.count (fun k : K => fouriermanWave (fun j => (k j : ℝ)))
      (measurable_of_countable _) f hν M h (cap-s) hh₀
      (fun r F => (∀ x : T, HasSum (fun k : K => mFourier k x • F k) (u (s+r) x)) ∧
        ‖u (s+r)‖ ≤ r^(-(1/4:ℝ)) * (2*M))) :
    let wave := fun k : K => fouriermanWave (fun j => (k j : ℝ))
    let cover := fun x : X => (fun j => (x j : UnitAddCircle))
    ∃ U : FouriermanPath h (Lp V 1 (Measure.count : Measure K)), ∃ R : ℝ → Lp V 1 (Measure.count : Measure K),
      let F := fun t => fouriermanUnweight U (t-s)
      let W := fun t => fouriermanPeriodicSynthesis (F t)
      FouriermanUniformTrace (fun z : C(T,V) => ⇑z) (fun t => ⇑(u t)) s cap h W ∧
      ContinuousOn (fun t => fouriermanPeriodicSynthesis (R (t-s))) (Ioc s (s+h)) ∧
      (∀ t ∈ Ioo s (s+h), HasDerivAt W (fouriermanPeriodicSynthesis (R (t-s))) t) ∧
      ∀ t ∈ Ioc s (s+h), (⇑(R (t-s)) =ᵐ[Measure.count] fouriermanMomentumRate Measure.count wave ν (F t)) ∧
        ContDiff ℝ ∞ (fun x => W t (cover x)) ∧
        let a := fouriermanPressureAmplitude Measure.count wave (F t) (F t)
        ∀ (p : C(T,ℂ)) (c : ℂ), (∀ z : T, HasSum (fun k : K => mFourier k z • a k) (p z + c)) →
          ContDiff ℝ ∞ (fun x => p (cover x)) := by
  intro wave cover
  obtain ⟨A,U,_,_,hfree,hfix,trace⟩ := fourierman_periodic_uniform_trace hs hh hν hh₀ f u matchH
  obtain ⟨R,hR,rate,hd⟩ := fourierman_periodic_physical_evolution hν hh₀ f A U hfree hfix
  refine ⟨U,R,trace,hR.comp (continuous_id.sub continuous_const).continuousOn
    (fun t ht => ⟨sub_pos.mpr ht.1,by linarith [ht.2]⟩),?_,?_⟩
  · intro t ht
    exact (hd (t-s) ⟨sub_pos.mpr ht.1,by linarith [ht.2]⟩).comp_sub_const t s
  · intro t ht
    let r : Ioc (0:ℝ) h := ⟨t-s,sub_pos.mpr ht.1,by linarith [ht.2]⟩
    exact ⟨rate _ r.property,fourierman_periodic_spatial_smooth hν hh₀ f A U hfree hfix r,
      fourierman_periodic_pressure_spatial_smooth hν hh₀ f A U hfree hfix r⟩

end
end Mejor.Fourierman

#print axioms Mejor.Fourierman.fourierman_euclidean_physical_evolution
#print axioms Mejor.Fourierman.fourierman_periodic_physical_evolution

#print axioms Mejor.Fourierman.fourierman_euclidean_regular_endpoint
#print axioms Mejor.Fourierman.fourierman_periodic_regular_endpoint
