import Spine.Bridges.CriticalPressure
import PriorityIdentities.FouriermanMomentumIdentity

namespace AttackOnStokes.Bridges.CriticalPhysical
open MeasureTheory Set FourierTrace FourierProjection StokesSpectrum CriticalEndpoint CriticalPressure
open Mejor.Fourierman
open scoped ENNReal InnerProductSpace Interval

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 700000

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : Model d Ω) (b : Bool)

/-- The native viscous chart really is multiplication by the Laplacian
symbol on the physical velocity coefficients, including the low frequencies. -/
theorem viscous_raw (s : ℝ) (u : H M) :
    coefficients M (s-1) (D M b u) =ᵐ[M.μ] fun ξ => StokesSpectrum.wave M b ξ • coefficients M (s+1/2) (SpectralInterpolation.middle M u) ξ := by
  filter_upwards [multiplier_ae M (viscous M b) u, SpectralInterpolation.read_middle M s u] with ξ h hm
  rw [hm]
  unfold coefficients
  rw [h,smul_smul,smul_smul]
  congr 1
  change M.m ξ ^ (-(s-1)/2) * (StokesSpectrum.wave M b ξ / M.m ξ) = _
  have hp := zero_lt_one.trans_le (M.one_le ξ)
  calc
    _ = StokesSpectrum.wave M b ξ * (M.m ξ ^ (-(s-1)/2) * M.m ξ ^ (-(1:ℝ))) := by rw [Real.rpow_neg_one]; ring
    _ = _ := by rw [← Real.rpow_add hp]; congr 2; ring

/-- On the native spectral graph this is the Fourier coefficient of the
weak time derivative, without the viscous part. -/
def derivative (s : ℝ) {T : ℝ} (x : Slab M T) (t : ℝ) := coefficients M (s-1) (x.1.2.2 t)

theorem split_rate (s ν : ℝ) {T : ℝ} (x : Slab M T) (t : ℝ) :
    rate M b (s-1) ν x t =ᵐ[M.μ] fun ξ => derivative M s x t ξ +
      (ν * StokesSpectrum.wave M b ξ) • coefficients M (s+1/2) (mid M x t) ξ := by
  filter_upwards [FluxNorm.raw_add M (s-1) (x.1.2.2 t) (ν • D M b (x.1.2.1 t)),
    FluxNorm.raw_smul M (s-1) ν (D M b (x.1.2.1 t)),viscous_raw M b s (x.1.2.1 t)] with ξ ha hv hw
  change coefficients M (s-1) (x.1.2.2 t + ν • D M b (x.1.2.1 t)) ξ = _
  simp only [Pi.add_apply, Pi.smul_apply] at ha hv
  rw [ha,hv,hw,smul_smul]
  rfl

variable {G : Type*} [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
variable (μ : Measure G) [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] [μ.IsAddRightInvariant]
variable {n : ℕ}
private def pressureMap (k : Velocity n) : Velocity n →L[ℂ] ℂ :=
  (Complex.I / ((‖k‖^2:ℝ):ℂ)) • innerSL ℂ k

private theorem pressureMap_apply (k w : Velocity n) : pressureMap k w = pressure k w := by
  change (Complex.I / ((‖k‖^2:ℝ):ℂ)) * ⟪k,w⟫_ℂ = Complex.I * (⟪k,w⟫_ℂ / ((‖k‖^2:ℝ):ℂ))
  ring

omit [BorelSpace G] [SecondCountableTopology G] [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] [μ.IsAddRightInvariant] in
private theorem pressure_pull (k : Velocity n) (u v : G → Velocity n) (z : G)
    (hi : Integrable (fun y => (Complex.I * ⟪k,u y⟫_ℂ) • v (z-y)) μ) :
    pressure k (∫ y, (Complex.I * ⟪k,u y⟫_ℂ) • v (z-y) ∂μ) =
      ∫ y, -(⟪k,u y⟫_ℂ * ⟪k,v (z-y)⟫_ℂ / ((‖k‖^2:ℝ):ℂ)) ∂μ := by
  rw [← pressureMap_apply,← (pressureMap k).integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with y
  rw [pressureMap_apply,pressure,inner_smul_right]
  let a := ⟪k,u y⟫_ℂ
  let c := ⟪k,v (z-y)⟫_ℂ
  let q : ℂ := (‖k‖^2:ℝ)
  change Complex.I * ((Complex.I * a * c)/q) = -(a*c/q)
  calc
    _ = (Complex.I*Complex.I) * (a*c/q) := by ring
    _ = _ := by rw [Complex.I_mul_I,neg_one_mul]

omit [SecondCountableTopology G] [SFinite μ] [μ.IsAddRightInvariant] in
private theorem conv_inputs {f : G → Velocity n} {F : Lp (Velocity n) 1 μ}
    (eq : ⇑F =ᵐ[μ] f) (z : G) : ∀ᵐ y ∂μ, F y = f y ∧ F (z-y) = f (z-y) := by
  have pres : MeasurePreserving (fun y => z-y) μ μ := by
    simpa only [Function.comp_def,sub_eq_add_neg] using (measurePreserving_add_left μ z).comp (Measure.measurePreserving_neg μ)
  exact eq.and (pres.quasiMeasurePreserving.ae eq)

omit [SecondCountableTopology G] [SFinite μ] [μ.IsAddRightInvariant] in
/-- The order-zero scalar multiplier of the raw profile agrees at every frequency
with the native Helmholtz pressure, including the zero mode. -/
theorem pressure_amplitude_raw (k : G → Velocity n) {f : G → Velocity n}
    (hf : MemLp f 2 μ) (z : G) :
    fouriermanPressureAmplitude μ k f f z = pressure (k z) (divergence μ k f f z) := by
  rw [divergence,pressure_pull μ _ _ _ _ (CriticalPressure.integrable_div μ hf hf (k z) z)]
  rfl

omit [SecondCountableTopology G] [SFinite μ] [μ.IsAddRightInvariant] in
/-- The native Helmholtz pressure equals the scalar convolution used in Fourier inversion. -/
theorem pressure_amplitude (k : G → Velocity n) {f : G → Velocity n} {F : Lp (Velocity n) 1 μ}
    (eq : ⇑F =ᵐ[μ] f) (hf : MemLp f 2 μ) (z : G) :
    fouriermanPressureAmplitude μ k F F z = pressure (k z) (divergence μ k f f z) := by
  have hi := CriticalPressure.integrable_div μ hf hf (k z) z
  rw [divergence,pressure_pull μ _ _ _ _ hi]
  change (∫ y, -(⟪k z,F y⟫_ℂ * ⟪k z,F (z-y)⟫_ℂ / ((‖k z‖^2:ℝ):ℂ)) ∂μ) = _
  apply integral_congr_ae
  filter_upwards [conv_inputs μ eq z] with y he
  rw [he.1,he.2]

theorem wave_eq (ξ : EuclideanSpace ℝ (Fin n)) :
    fouriermanWave ξ.ofLp = FluxEnergy.wave ξ := by
  ext i; simp [fouriermanWave,FluxEnergy.wave,Complex.real_smul]

variable (freq : G → EuclideanSpace ℝ (Fin n)) (hm : Measurable freq)
variable (hsub : ∀ a b, freq (a-b) = freq a - freq b)

private theorem weight_mono (x a : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) (j : ℕ) :
    ‖x^j * a‖ ≤ (1+x)^j * a := by
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx _) ha)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx (by linarith) _) ha

omit [μ.IsAddLeftInvariant] [μ.IsNegInvariant] in
include hm hsub in
/-- The order-zero pressure convolution preserves every polynomial spatial L¹ weight. -/
theorem pressure_weighted (k : G → Velocity n) (hw : Measurable k)
    (F : Lp (Velocity n) 1 μ) {j : ℕ}
    (mom : Integrable (fun ξ => (1 + ‖freq ξ‖)^j * ‖F ξ‖) μ) :
    Integrable (fun ξ => (1 + ‖freq ξ‖)^j * ‖fouriermanPressureAmplitude μ k F F ξ‖) μ := by
  let w := fun ξ => (1 + ‖freq ξ‖)^j
  have hwm : Measurable w := (measurable_const.add hm.norm).pow_const _
  have submul : ∀ a b, w a ≤ w b * w (a-b) := by
    intro a b
    dsimp only [w]
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have he : freq a = freq b + freq (a-b) := by rw [hsub]; abel
    have hh := norm_add_le (freq b) (freq (a-b))
    rw [← he] at hh
    nlinarith [mul_nonneg (norm_nonneg (freq b)) (norm_nonneg (freq (a-b)))]
  exact (fourierman_pressure_weighted μ k hw F F w hwm (fun ξ => by dsimp [w]; positivity) submul mom mom).1

include hm hsub in
/-- All velocity moments control the actual graph pressure, with the same weights. -/
theorem raw_pressure_weighted (k : G → Velocity n) (hw : Measurable k) (f : G → Velocity n)
    (hf : MemLp f 2 μ) (mom : ∀ j : ℕ, Integrable (fun ξ => (1 + ‖freq ξ‖)^j * ‖f ξ‖) μ) (j : ℕ) :
    Integrable (fun ξ => (1 + ‖freq ξ‖)^j * ‖pressure (k ξ) (divergence μ k f f ξ)‖) μ := by
  have int : Integrable f μ := (integrable_norm_iff hf.1).mp (by simpa using mom 0)
  let F := int.toL1 f
  have hF : ⇑F =ᵐ[μ] f := int.coeFn_toL1
  have hi := pressure_weighted μ freq hm hsub k hw F (j := j) ((mom j).congr (by
    filter_upwards [hF] with ξ eq
    rw [eq]))
  apply hi.congr
  filter_upwards with ξ
  rw [pressure_amplitude μ k hF hf ξ]

/-- The momentum balance before inverse Fourier synthesis. -/
abbrev FrequencyBalance (k : G → Velocity n) (ν : ℝ) (f r : G → Velocity n) : Prop :=
  ∀ᵐ ξ ∂μ, let q := divergence μ k f f ξ
    r ξ + (ν * ‖k ξ‖^2) • f ξ + q + gradient (k ξ) (pressure (k ξ) q) = 0

omit [SecondCountableTopology G] [SFinite μ] [μ.IsAddRightInvariant] in
/-- The conservative momentum rate computed from an L¹ representative agrees with
viscosity, unprojected convection and the native scalar pressure of the raw profile. -/
theorem rate_formula (ν : ℝ) (k : G → Velocity n) (f : G → Velocity n) (hf : MemLp f 2 μ)
    (F : Lp (Velocity n) 1 μ) (hF : ⇑F =ᵐ[μ] f) :
    fouriermanMomentumRate μ k ν F =ᵐ[μ] fun ξ =>
      let q := divergence μ k f f ξ; -((ν * ‖k ξ‖^2) • f ξ + q + gradient (k ξ) (pressure (k ξ) q)) := by
  filter_upwards [hF] with ξ hFξ
  let q := divergence μ k f f ξ
  have adv : (∫ y, (Complex.I * ⟪k ξ,F y⟫_ℂ) • F (ξ-y) ∂μ) = q := by
    apply integral_congr_ae
    filter_upwards [conv_inputs μ hF ξ] with y eq
    rw [eq.1,eq.2]
  change (-(ν * ‖k ξ‖^2)) • F ξ - ((∫ y, (Complex.I * ⟪k ξ,F y⟫_ℂ) • F (ξ-y) ∂μ) + gradient (k ξ) (fouriermanPressureAmplitude μ k F F ξ)) = _
  rw [adv,pressure_amplitude μ k hF hf ξ,hFξ,neg_smul]
  dsimp only [q]
  abel

omit [SecondCountableTopology G] [SFinite μ] [μ.IsAddRightInvariant] in
/-- The full Wiener momentum rate is an exact representative of the native graph derivative. -/
theorem rate_of_balance {ν : ℝ} (k : G → Velocity n) (f r : G → Velocity n) (hf : MemLp f 2 μ)
    (F : Lp (Velocity n) 1 μ) (hF : ⇑F =ᵐ[μ] f) (bal : FrequencyBalance μ k ν f r) :
    r =ᵐ[μ] fouriermanMomentumRate μ k ν F := by
  filter_upwards [rate_formula μ ν k f hf F hF,bal] with ξ hr hb
  rw [hr]
  exact eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using hb)

include hm hsub in
/-- Synthesis of the native spectral balance on a spatial slice. The only
polynomial moments required are those of the velocity itself. -/
theorem slice {ν : ℝ} (f r : G → Velocity n)
    (hf : MemLp f 2 μ) (F : Lp (Velocity n) 1 μ)
    (hF : ⇑F =ᵐ[μ] f)
    (mom : ∀ k : ℕ, Integrable (fun ξ => (1 + ‖freq ξ‖)^k * ‖F ξ‖) μ)
    (sol : ∀ᵐ ξ ∂μ, ⟪fouriermanWave (freq ξ).ofLp, f ξ⟫_ℂ = 0)
    (bal : ∀ᵐ ξ ∂μ,
      let k := fun z => fouriermanWave (freq z).ofLp
      let q := divergence μ k f f ξ
      r ξ + (ν * ‖k ξ‖^2) • f ξ + q + gradient (k ξ) (pressure (k ξ) q) = 0)
    (c : ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    let k := fun ξ => fouriermanWave (freq ξ).ofLp
    let u := fouriermanSynthesis μ freq (⇑F)
    let p := fun z => fouriermanSynthesis μ freq (fouriermanPressureAmplitude μ k F F) z - c
    (∑ j, fouriermanPartial j u x j) = 0 ∧
      ∀ i, fouriermanSynthesis μ freq r x i +
        (∑ j, u x j • fouriermanPartial j u x) i + fouriermanPartial i p x =
          ν • (∑ j, fouriermanPartial j (fouriermanPartial j u) x) i := by
  let k := fun ξ => fouriermanWave (freq ξ).ofLp
  have hw : Measurable k := by unfold k fouriermanWave; fun_prop
  apply fourierman_synthesis_momentum_of_rate μ freq hm hsub F r _ _ _ _ c x
  · exact rate_of_balance μ k f r hf F hF bal
  · intro j
    apply (mom j).mono' ((hm.norm.pow_const j).aestronglyMeasurable.mul (Lp.aestronglyMeasurable F).norm)
    filter_upwards with ξ
    exact weight_mono _ _ (norm_nonneg _) (norm_nonneg _) j
  · intro j
    have hi := pressure_weighted μ freq hm hsub k hw F (mom j)
    have hp := (fourierman_pressure_L1 μ k hw F F).1.aestronglyMeasurable
    apply hi.mono' ((hm.norm.pow_const j).aestronglyMeasurable.mul hp.norm)
    filter_upwards with ξ
    exact weight_mono _ _ (norm_nonneg _) (norm_nonneg _) j
  · filter_upwards [hF,sol] with ξ h hs
    simpa only [h] using hs


/-- The incompressible physical momentum equation at every spatial point, with
the inverse Fourier synthesis of the graph's time-rate coefficient. -/
def PhysicalBalance (ν : ℝ) (f r : G → Velocity n) (pHat : G → ℂ) : Prop :=
  let u := fouriermanSynthesis μ freq f
  ∀ (c : ℂ) (x : EuclideanSpace ℝ (Fin n)),
    let p := fun z => fouriermanSynthesis μ freq pHat z - c
    (∑ j, fouriermanPartial j u x j) = 0 ∧
      ∀ i, fouriermanSynthesis μ freq r x i +
        (∑ j, u x j • fouriermanPartial j u x) i + fouriermanPartial i p x =
          ν • (∑ j, fouriermanPartial j (fouriermanPartial j u) x) i

include hm hsub in
theorem physical_slice {ν : ℝ} (f r : G → Velocity n)
    (hf : MemLp f 2 μ)
    (mom : ∀ k : ℕ, Integrable (fun ξ => (1 + ‖freq ξ‖)^k * ‖f ξ‖) μ)
    (sol : ∀ᵐ ξ ∂μ, ⟪fouriermanWave (freq ξ).ofLp, f ξ⟫_ℂ = 0)
    (bal : ∀ᵐ ξ ∂μ,
      let k := fun z => fouriermanWave (freq z).ofLp
      let q := divergence μ k f f ξ
      r ξ + (ν * ‖k ξ‖^2) • f ξ + q + gradient (k ξ) (pressure (k ξ) q) = 0) :
    let k := fun z => fouriermanWave (freq z).ofLp
    PhysicalBalance μ freq ν f r (fun ξ => pressure (k ξ) (divergence μ k f f ξ)) := by
  let k := fun z => fouriermanWave (freq z).ofLp
  have int : Integrable f μ := (integrable_norm_iff hf.1).mp (by simpa using mom 0)
  let F := int.toL1 f
  have hF : ⇑F =ᵐ[μ] f := int.coeFn_toL1
  have synth : fouriermanSynthesis μ freq (⇑F) = fouriermanSynthesis μ freq f := by
    funext x
    apply integral_congr_ae
    filter_upwards [hF] with ξ eq
    rw [eq]
  have press : fouriermanPressureAmplitude μ k F F = fun ξ => pressure (k ξ) (divergence μ k f f ξ) :=
    funext (pressure_amplitude μ k hF hf)
  dsimp only [PhysicalBalance]
  intro c x
  have S := slice μ freq hm hsub f r hf F hF (fun j => (mom j).congr (by
    filter_upwards [hF] with ξ e
    rw [e])) sol bal c x
  dsimp only at S ⊢
  dsimp only [k] at press
  rw [synth,press] at S
  exact S

include hm hsub in
/-- The pointwise spatial equation at every smooth Fourier state, using the full
(non-weak) physical momentum rate. No choice of time representative is needed. -/
theorem physical_rate_slice {ν : ℝ} (f : G → Velocity n) (hf : MemLp f 2 μ)
    (F : Lp (Velocity n) 1 μ) (hF : ⇑F =ᵐ[μ] f)
    (mom : ∀ j : ℕ, Integrable (fun ξ => (1 + ‖freq ξ‖)^j * ‖f ξ‖) μ)
    (sol : ∀ᵐ ξ ∂μ, ⟪fouriermanWave (freq ξ).ofLp, f ξ⟫_ℂ = 0) :
    let k := fun z => fouriermanWave (freq z).ofLp
    PhysicalBalance μ freq ν f (fouriermanMomentumRate μ k ν F)
      (fun ξ => pressure (k ξ) (divergence μ k f f ξ)) := by
  let k := fun z => fouriermanWave (freq z).ofLp
  apply physical_slice μ freq hm hsub f _ hf mom sol
  filter_upwards [rate_formula μ ν k f hf F hF] with ξ hr
  dsimp only at hr ⊢
  rw [hr]
  dsimp only [k]
  abel

namespace Euclidean
open SpatialFlux.Euclidean
variable (n : ℕ)

private theorem eigen (ξ : FourierTrace.Euclidean (n+2)) :
    StokesSpectrum.wave (m n) true ξ = ‖k n ξ‖^2 := by
  rw [FluxEnergy.square_wave, ← EuclideanSpace.real_norm_sq_eq]
  change 1 + 4*Real.pi^2*‖ξ‖^2 - 1 = _
  ring

private theorem balance {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (x : Slab (m n) T)
    (hx : solves (m n) true (-(B n)) hT hν x) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), FrequencyBalance volume (k n) ν (raw n (mid (m n) x t)) (derivative (m n) ((n:ℝ)/2) x t) := by
  filter_upwards [CriticalPressure.Euclidean.momentum n hT hν x hx (mid (m n) x) .rfl] with t hb
  let f := raw n (mid (m n) x t)
  let r := derivative (m n) ((n:ℝ)/2) x t
  filter_upwards [hb,split_rate (m n) true ((n:ℝ)/2) ν x t] with ξ h hr
  rw [← CriticalPressure.gradient_wave] at h
  rw [eigen n ξ] at hr
  have ha : (n:ℝ)/2 + 1/2 = SpatialFlux.alpha n := by unfold SpatialFlux.alpha; ring
  rw [ha] at hr
  dsimp only
  change r ξ + _ • f ξ + _ + _ = 0
  rw [← hr]
  exact h

theorem spectral_rate {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (x : Slab (m n) T)
    (hx : solves (m n) true (-(B n)) hT hν x) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ F : Lp (Velocity (n+2)) 1 (volume : Measure (FourierTrace.Euclidean (n+2))),
      ⇑F =ᵐ[volume] raw n (mid (m n) x t) →
      derivative (m n) ((n:ℝ)/2) x t =ᵐ[volume] fouriermanMomentumRate volume (k n) ν F := by
  filter_upwards [balance n hT hν x hx] with t hb
  intro F hF
  exact rate_of_balance _ _ _ _ ((input n).mem _) F hF hb

/-- On each signed graph slab, the actual Fourier pressure and graph time-rate
satisfy ordinary spatial momentum at all points of almost every regular slice. -/
theorem momentum {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (x : Slab (m n) T)
    (hx : solves (m n) true (-(B n)) hT hν x) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      let f := raw n (mid (m n) x t)
      (∀ j : ℕ, Integrable (fun ξ => (1 + ‖ξ‖)^j * ‖f ξ‖)) →
      PhysicalBalance volume id ν f (derivative (m n) ((n:ℝ)/2) x t)
        (CriticalPressure.Euclidean.pHat n (mid (m n) x t)) := by
  filter_upwards [balance n hT hν x hx] with t hb
  dsimp only
  intro mom
  let f := raw n (mid (m n) x t)
  let r := derivative (m n) ((n:ℝ)/2) x t
  have wk : (fun z : FourierTrace.Euclidean (n+2) => fouriermanWave (id z).ofLp) = k n :=
    funext wave_eq
  have hs := physical_slice (ν := ν) volume id measurable_id (fun _ _ => rfl) f r ((input n).mem _) mom
  rw [wk] at hs
  apply hs
  · filter_upwards [CriticalEuclidean.transverse (m n) (SpatialFlux.alpha n) (mid (m n) x t)] with ξ eq
    rw [wave_eq]
    exact eq
  · exact hb

end Euclidean


namespace Periodic
open SpatialFlux.Periodic
variable (n : ℕ)

def latticeFreq (z : SpatialFlux.Periodic.G n) : FourierTrace.Euclidean (n+2) :=
  WithLp.toLp 2 (fun i => (z i : ℝ))

private theorem sub (a b : SpatialFlux.Periodic.G n) : latticeFreq n (a-b) = latticeFreq n a - latticeFreq n b := by
  ext i
  simp [latticeFreq]

/-- The derivative has the same zero-mean gauge as the velocity on the torus. -/
def rateModes {T : ℝ} (x : Slab (m n false) T) (t : ℝ) (z : SpatialFlux.Periodic.G n) : Velocity (n+2) :=
  if h : z = 0 then 0 else derivative (m n false) ((n:ℝ)/2) x t ⟨z,h⟩

private theorem eigen (z : FourierTrace.Lattice (n+2)) :
    StokesSpectrum.wave (m n false) true z = ‖k n z.1‖^2 := by
  rw [FluxEnergy.square_wave]
  change 1 + (4*Real.pi^2 * ∑ i, (z.1 i : ℝ)^2) - 1 = _
  ring

private theorem balance {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (x : Slab (m n false) T)
    (hx : solves (m n false) true (-(B n false)) hT hν x) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), FrequencyBalance Measure.count (k n) ν (raw n false (mid (m n false) x t)) (rateModes n x t) := by
  filter_upwards [CriticalPressure.Periodic.momentum n hT hν x hx (mid (m n false) x) .rfl] with t hb
  let f := raw n false (mid (m n false) x t)
  apply Measure.ae_count_iff.mpr
  intro z
  dsimp only
  by_cases hz : z = 0
  · subst z
    have hk : k n 0 = 0 := by ext i; simp [k,FluxEnergy.wave]
    simp [hk,raw_zero,rateModes,divergence,CriticalPressure.gradient]
  · let j : FourierTrace.Lattice (n+2) := ⟨z,hz⟩
    have h := hb j
    have hr := Measure.ae_count_iff.mp (split_rate (m n false) true ((n:ℝ)/2) ν x t) j
    have ha : (n:ℝ)/2 + 1/2 = SpatialFlux.alpha n := by unfold SpatialFlux.alpha; ring
    dsimp only at hr
    rw [ha,eigen n j] at hr
    have hf : f z = coefficients (m n false) (SpatialFlux.alpha n) (mid (m n false) x t) j := raw_sub n false _ j
    change rateModes n x t z + _ • f z + _ + _ = 0
    rw [rateModes,dif_neg hz,hf,← hr]
    exact h

theorem spectral_rate {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (x : Slab (m n false) T)
    (hx : solves (m n false) true (-(B n false)) hT hν x) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ F : Lp (Velocity (n+2)) 1 (Measure.count : Measure (SpatialFlux.Periodic.G n)),
      ⇑F =ᵐ[Measure.count] raw n false (mid (m n false) x t) →
      rateModes n x t =ᵐ[Measure.count] fouriermanMomentumRate Measure.count (k n) ν F := by
  filter_upwards [balance n hT hν x hx] with t hb
  intro F hF
  exact rate_of_balance _ _ _ _ ((input n false).mem _) F hF hb

theorem momentum {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (x : Slab (m n false) T)
    (hx : solves (m n false) true (-(B n false)) hT hν x) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      let f := raw n false (mid (m n false) x t)
      (∀ j : ℕ, Integrable (fun z => (1 + ‖latticeFreq n z‖)^j * ‖f z‖) Measure.count) →
      PhysicalBalance Measure.count (latticeFreq n) ν f (rateModes n x t)
        (CriticalPressure.Periodic.pHat n (mid (m n false) x t)) := by
  filter_upwards [balance n hT hν x hx] with t hb
  dsimp only
  intro mom
  let f := raw n false (mid (m n false) x t)
  have wk : (fun z => fouriermanWave (latticeFreq n z).ofLp) = k n := funext (fun z => wave_eq (latticeFreq n z))
  have hs := physical_slice (ν := ν) Measure.count (latticeFreq n) (measurable_of_countable _) (sub n) f (rateModes n x t) ((input n false).mem _) mom
  rw [wk] at hs
  apply hs
  · apply Measure.ae_count_iff.mpr
    intro z
    by_cases hz : z = 0
    · subst z; simp [f,raw_zero]
    · have h := Measure.ae_count_iff.mp (CriticalEuclidean.transverse (m n false) (SpatialFlux.alpha n) (mid (m n false) x t)) ⟨z,hz⟩
      rw [wave_eq]
      dsimp only [f,raw]
      rw [dif_neg hz]
      exact h
  · exact hb

end Periodic
#print axioms Euclidean.spectral_rate
#print axioms Periodic.spectral_rate
#print axioms Euclidean.momentum
#print axioms Periodic.momentum

end
end AttackOnStokes.Bridges.CriticalPhysical
