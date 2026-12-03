import PriorityIdentities.FouriermanSmoothing
import PriorityIdentities.FouriermanPressure
import Mathlib.Analysis.Fourier.FourierTransformDeriv

namespace Mejor.Fourierman
open MeasureTheory Set Filter FourierTransform UnitAddTorus
open scoped ENNReal FourierTransform Topology ContDiff RealInnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)
local notation "V" => EuclideanSpace ℂ (Fin d)
local notation "K" => Fin d → ℤ
local notation "T" => UnitAddTorus (Fin d)

private theorem wave_norm (v : X) : ‖fouriermanWave v.ofLp‖ = 2 * Real.pi * ‖v‖ := by
  rw [fourierman_wave_norm, ← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg v)]

section Spectrum
variable {G : Type*} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
    (μ : Measure G) [SFinite μ] [μ.IsAddRightInvariant]
    (freq : G → EuclideanSpace ℝ (Fin d)) (hm : Measurable freq) (hsub : ∀ x y, freq (x-y) = freq x - freq y)

omit [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G] in
include hsub in
private theorem wave_subadd (x y : G) :
    ‖fouriermanWave (freq x).ofLp‖ ≤ ‖fouriermanWave (freq y).ofLp‖ + ‖fouriermanWave (freq (x-y)).ofLp‖ := by
  simp only [wave_norm,hsub,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have he : freq x = freq y + (freq x - freq y) := by rw [add_comm,sub_add_cancel]
  calc
    ‖freq x‖ = ‖freq y + (freq x - freq y)‖ := congrArg norm he
    _ ≤ _ := norm_add_le _ _

include hm hsub in
private theorem weighted_frequency_moments {ν h : ℝ} (hν : 0 < ν) (hh : 0 ≤ h)
    (f : G → V) (A U : FouriermanPath h (Lp V 1 μ))
    (hfree : ∀ r : Ioc (0:ℝ) h, ⇑(A r) =ᵐ[μ] fun ξ => r.val^(1/4:ℝ) •
      (Real.exp (-(ν*r*‖fouriermanWave (freq ξ).ofLp‖^2)) • f ξ))
    (hfix : U = A - fouriermanPathDuhamel μ (fun ξ => fouriermanWave (freq ξ).ofLp)
      (by unfold fouriermanWave; fun_prop) hν hh U U)
    (t : Ioc (0:ℝ) h) (n : ℕ) :
    Integrable (fun ξ => (1 + ‖freq ξ‖)^n * ‖fouriermanUnweight U t.val ξ‖) μ := by
  let wave := fun ξ => fouriermanWave (freq ξ).ofLp
  have hw : Measurable wave := by unfold wave fouriermanWave; fun_prop
  obtain ⟨_,_,H⟩ := fourierman_mild_wiener_moments μ wave hw (wave_subadd freq hsub)
    hν hh f A U hfree hfix (2*n) t.property.1 t.property.2
  apply (H t.val ⟨le_rfl,t.property.2⟩).1.mono' (((measurable_const.add hm.norm).pow_const n).aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable _).norm)
  apply Eventually.of_forall
  intro ξ
  simp only [Pi.mul_apply,Pi.add_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) n) (norm_nonneg _))]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [fouriermanWienerWeight,pow_mul]
  apply pow_le_pow_left₀ (add_nonneg zero_le_one (norm_nonneg _))
  have hn : ‖freq ξ‖ ≤ ‖wave ξ‖ := by
    change ‖freq ξ‖ ≤ ‖fouriermanWave (freq ξ).ofLp‖
    rw [wave_norm]
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.pi_gt_three])
  nlinarith [Real.sq_sqrt (norm_nonneg (wave ξ)), Real.sqrt_nonneg ‖wave ξ‖]

end Spectrum

private theorem ordinary_moment {G E : Type*} [MeasurableSpace G] [NormedAddCommGroup E]
    {μ : Measure G} {freq : G → EuclideanSpace ℝ (Fin d)} (hm : Measurable freq) {F : G → E}
    (hF : AEStronglyMeasurable F μ) (n : ℕ)
    (hi : Integrable (fun ξ => (1+‖freq ξ‖)^n * ‖F ξ‖) μ) :
    Integrable (fun ξ => ‖freq ξ‖^n * ‖F ξ‖) μ := by
  apply hi.mono' ((hm.norm.pow_const n).aestronglyMeasurable.mul hF.norm)
  apply Eventually.of_forall
  intro ξ
  simp only [Pi.mul_apply,Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) n) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) n) (norm_nonneg _)

section Spectrum
variable {G : Type*} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
    (μ : Measure G) [SFinite μ] [μ.IsAddRightInvariant]
    (freq : G → EuclideanSpace ℝ (Fin d)) (hm : Measurable freq) (hsub : ∀ x y, freq (x-y) = freq x - freq y)

include hm hsub in
private theorem pressure_moments (F : Lp V 1 μ)
    (H : ∀ n : ℕ, Integrable (fun ξ => (1+‖freq ξ‖)^n * ‖F ξ‖) μ) (n : ℕ) :
    Integrable (fun ξ => ‖freq ξ‖^n * ‖fouriermanPressureAmplitude μ
      (fun ξ => fouriermanWave (freq ξ).ofLp) F F ξ‖) μ := by
  let wave := fun ξ => fouriermanWave (freq ξ).ofLp
  have hw : Measurable wave := by unfold wave fouriermanWave; fun_prop
  let w := fun ξ => (1+‖freq ξ‖)^n
  have wsub (x y : G) : w x ≤ w y * w (x-y) := by
    dsimp only [w]
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have he : freq x = freq y + freq (x-y) := by rw [hsub,add_comm,sub_add_cancel]
    have hb := norm_add_le (freq y) (freq (x-y))
    rw [← he] at hb
    nlinarith only [hb,mul_nonneg (norm_nonneg (freq y)) (norm_nonneg (freq (x-y)))]
  exact ordinary_moment hm (fourierman_pressure_L1 μ wave hw F F).1.aestronglyMeasurable n
    (fourierman_pressure_weighted μ wave hw F F w (by dsimp [w]; fun_prop) (fun _ => by dsimp [w]; positivity)
      wsub (H n) (H n)).1

end Spectrum

private theorem smooth_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : X → E}
    (H : ∀ n : ℕ, Integrable (fun ξ => ‖ξ‖^n * ‖F ξ‖)) : ContDiff ℝ ∞ (𝓕⁻ F) := by
  have hs := Real.contDiff_fourier (N := ⊤) (f := F) (fun n _ => H n)
  rw [show 𝓕⁻ F = (𝓕 F) ∘ (fun x : X => -x) from funext (Real.fourierInv_eq_fourier_neg F)]
  exact hs.comp contDiff_id.neg

/-- Spatial smoothness of the actual inverse Fourier velocity at every positive
elapsed time, including the former cap when the restart crosses it. -/
theorem fourierman_euclidean_spatial_smooth {ν h : ℝ} (hν : 0 < ν) (hh : 0 ≤ h)
    (f : X → V) (A U : FouriermanPath h (Lp V 1 (volume : Measure X)))
    (hfree : ∀ r : Ioc (0:ℝ) h, ⇑(A r) =ᵐ[volume] fun ξ => r.val^(1/4:ℝ) •
      (Real.exp (-(ν*r*‖fouriermanWave ξ.ofLp‖^2)) • f ξ))
    (hfix : U = A - fouriermanPathDuhamel volume (fun ξ : X => fouriermanWave ξ.ofLp)
      (by unfold fouriermanWave; fun_prop) hν hh U U) (t : Ioc (0:ℝ) h) :
    ContDiff ℝ ∞ (𝓕⁻ (⇑(fouriermanUnweight U t.val) : X → V)) := by
  have H := weighted_frequency_moments volume (id : X → X) measurable_id (fun _ _ => rfl) hν hh f A U hfree hfix t
  exact smooth_inverse (fun n => ordinary_moment (freq := id) measurable_id (Lp.aestronglyMeasurable _) n (H n))

/-- Spatial smoothness with the whole-space origin gauge. -/
theorem fourierman_euclidean_pressure_spatial_smooth {ν h : ℝ} (hν : 0 < ν) (hh : 0 ≤ h)
    (f : X → V) (A U : FouriermanPath h (Lp V 1 (volume : Measure X)))
    (hfree : ∀ r : Ioc (0:ℝ) h, ⇑(A r) =ᵐ[volume] fun ξ => r.val^(1/4:ℝ) •
      (Real.exp (-(ν*r*‖fouriermanWave ξ.ofLp‖^2)) • f ξ))
    (hfix : U = A - fouriermanPathDuhamel volume (fun ξ : X => fouriermanWave ξ.ofLp)
      (by unfold fouriermanWave; fun_prop) hν hh U U) (t : Ioc (0:ℝ) h) :
    let F := fouriermanUnweight U t.val
    let a := fouriermanPressureAmplitude volume (fun ξ : X => fouriermanWave ξ.ofLp) F F
    ContDiff ℝ ∞ (fun x : X => 𝓕⁻ a x - 𝓕⁻ a 0) := by
  intro F a
  have H := weighted_frequency_moments volume (id : X → X) measurable_id (fun _ _ => rfl) hν hh f A U hfree hfix t
  have hs : ContDiff ℝ ∞ (𝓕⁻ a) := smooth_inverse
    (pressure_moments volume (id : X → X) measurable_id (fun _ _ => rfl) F H)
  exact hs.sub contDiff_const

private def lattice (k : K) : X := WithLp.toLp 2 (fun j => (k j : ℝ))

private theorem lattice_sub (x y : K) : lattice (x-y) = lattice x - lattice y := by
  ext j
  change ((x j - y j : ℤ) : ℝ) = (x j : ℝ) - (y j : ℝ)
  exact Int.cast_sub _ _

private theorem lattice_embedding : MeasurableEmbedding (lattice (d := d)) := by
  refine ⟨?_,measurable_of_countable _,fun s _ => (s.to_countable.image _).measurableSet⟩
  intro x y he
  funext j
  have hj := congrArg (fun v : X => v j) he
  exact_mod_cast (show (x j : ℝ) = (y j : ℝ) from hj)

private theorem lattice_character (k : K) (x : X) :
    (𝐞 (inner ℝ (lattice k) x) : ℂ) = mFourier k (fun j => (x j : UnitAddCircle)) := by
  simp only [Real.fourierChar_apply,PiLp.inner_apply,Real.inner_apply,mFourier,
    ContinuousMap.coe_mk,fourier_coe_apply,Complex.ofReal_one,div_one]
  rw [← Complex.exp_sum]
  congr 1
  simp only [Complex.ofReal_mul,Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp [lattice]
  ring

private theorem smooth_lattice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (F : Lp E 1 (Measure.count : Measure K))
    (H : ∀ n : ℕ, Integrable (fun k => ‖lattice k‖^n * ‖F k‖) Measure.count) :
    ContDiff ℝ ∞ (fun x : X => fouriermanPeriodicSynthesis F (fun j => (x j : UnitAddCircle))) := by
  let g : X → E := Function.extend lattice F 0
  let μ : Measure X := Measure.map lattice (Measure.count : Measure K)
  have he (k : K) : g (lattice k) = F k := lattice_embedding.injective.extend_apply _ _ _
  have Hμ (n : ℕ) : Integrable (fun v : X => ‖v‖^n * ‖g v‖) μ := by
    apply lattice_embedding.integrable_map_iff.mpr
    simpa only [Function.comp_def,he] using H n
  let L := innerSL ℝ (E := X)
  let W := VectorFourier.fourierIntegral 𝐞 μ L.toLinearMap₁₂ g
  have hs : ContDiff ℝ ∞ W := VectorFourier.contDiff_fourierIntegral L (N := ⊤) (fun n _ => Hμ n)
  have eqn (x : X) : W (-x) = fouriermanPeriodicSynthesis F (fun j => (x j : UnitAddCircle)) := by
    change (∫ v : X, 𝐞 (-(inner ℝ v (-x))) • g v ∂Measure.map lattice (Measure.count : Measure K)) = _
    rw [lattice_embedding.integral_map]
    simp only [inner_neg_right,neg_neg,he,Circle.smul_def,lattice_character]
    let z : T := fun j => (x j : UnitAddCircle)
    have hi : Integrable (fun k : K => mFourier k z • F k) Measure.count := by
      apply (L1.integrable_coeFn F).norm.mono' (measurable_of_countable _).aestronglyMeasurable
      apply Eventually.of_forall
      intro k
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) ((mFourier k).norm_coe_le_norm z |>.trans_eq mFourier_norm)
    rw [integral_countable hi]
    simp only [Measure.real_def,Measure.count_singleton,ENNReal.toReal_one,one_smul]
    exact (fourierman_periodic_synthesis_hasSum F z).tsum_eq
  have hc : ContDiff ℝ ∞ (W ∘ (fun x : X => -x)) := hs.comp contDiff_id.neg
  rwa [show W ∘ (fun x : X => -x) = _ from funext eqn] at hc

/-- Smoothness on the real cover of the torus of the same normally convergent
Fourier series used to reconstruct the periodic velocity. -/
theorem fourierman_periodic_spatial_smooth {ν h : ℝ} (hν : 0 < ν) (hh : 0 ≤ h)
    (f : K → V) (A U : FouriermanPath h (Lp V 1 (Measure.count : Measure K)))
    (hfree : ∀ r : Ioc (0:ℝ) h, ⇑(A r) =ᵐ[Measure.count] fun k => r.val^(1/4:ℝ) •
      (Real.exp (-(ν*r*‖fouriermanWave (fun j => (k j : ℝ))‖^2)) • f k))
    (hfix : U = A - fouriermanPathDuhamel Measure.count (fun k : K => fouriermanWave (fun j => (k j : ℝ)))
      (measurable_of_countable _) hν hh U U) (t : Ioc (0:ℝ) h) :
    ContDiff ℝ ∞ (fun x : X => fouriermanPeriodicSynthesis (fouriermanUnweight U t.val)
      (fun j => (x j : UnitAddCircle))) := by
  have H := weighted_frequency_moments Measure.count lattice (measurable_of_countable _) lattice_sub hν hh f A U hfree hfix t
  exact smooth_lattice _ (fun n => ordinary_moment (measurable_of_countable lattice) (Lp.aestronglyMeasurable _) n (H n))

/-- Any pressure giving the same periodic Fourier readout, including the
Haar-normalized one, is spatially smooth on the real cover. -/
theorem fourierman_periodic_pressure_spatial_smooth {ν h : ℝ} (hν : 0 < ν) (hh : 0 ≤ h)
    (f : K → V) (A U : FouriermanPath h (Lp V 1 (Measure.count : Measure K)))
    (hfree : ∀ r : Ioc (0:ℝ) h, ⇑(A r) =ᵐ[Measure.count] fun k => r.val^(1/4:ℝ) •
      (Real.exp (-(ν*r*‖fouriermanWave (fun j => (k j : ℝ))‖^2)) • f k))
    (hfix : U = A - fouriermanPathDuhamel Measure.count (fun k : K => fouriermanWave (fun j => (k j : ℝ)))
      (measurable_of_countable _) hν hh U U) (t : Ioc (0:ℝ) h) :
    let F := fouriermanUnweight U t.val
    let a := fouriermanPressureAmplitude Measure.count (fun k : K => fouriermanWave (fun j => (k j : ℝ))) F F
    ∀ (p : C(T,ℂ)) (c : ℂ), (∀ z : T, HasSum (fun k : K => mFourier k z • a k) (p z + c)) →
      ContDiff ℝ ∞ (fun x : X => p (fun j => (x j : UnitAddCircle))) := by
  intro F a p c hp
  have H := weighted_frequency_moments Measure.count lattice (measurable_of_countable _) lattice_sub hν hh f A U hfree hfix t
  have hi : Integrable a Measure.count := (fourierman_pressure_L1 Measure.count _ (measurable_of_countable _) F F).1
  let P := hi.toL1 a
  have he (k : K) : P k = a k := Measure.ae_count_iff.mp hi.coeFn_toL1 k
  have hs := smooth_lattice P (fun n => by
    simp only [he]
    simpa [a,lattice] using pressure_moments Measure.count lattice (measurable_of_countable _) lattice_sub F H n)
  have heq (z : T) : p z = fouriermanPeriodicSynthesis P z - c := by
    apply eq_sub_of_add_eq
    exact (hp z).unique ((fourierman_periodic_synthesis_hasSum P z).congr_fun (fun k => by rw [he]))
  simpa only [heq] using hs.sub (g := fun _ => c) contDiff_const


/-- Ordinary polynomial moments of the velocity and pressure of one mild
slice in the physical frequency coordinates. -/
theorem fourierman_velocity_pressure_moments {G : Type*} [MeasurableSpace G] [AddCommGroup G]
    [MeasurableAdd₂ G] [MeasurableNeg G] (μ : Measure G) [SFinite μ] [μ.IsAddRightInvariant]
    (freq : G → X) (hm : Measurable freq) (hsub : ∀ x y, freq (x-y) = freq x - freq y)
    {ν h : ℝ} (hν : 0 < ν) (hh : 0 ≤ h) (f : G → V) (A U : FouriermanPath h (Lp V 1 μ))
    (hfree : ∀ r : Ioc (0:ℝ) h, ⇑(A r) =ᵐ[μ] fun ξ => r.val^(1/4:ℝ) •
      (Real.exp (-(ν*r*‖fouriermanWave (freq ξ).ofLp‖^2)) • f ξ))
    (hfix : U = A - fouriermanPathDuhamel μ (fun ξ => fouriermanWave (freq ξ).ofLp)
      (by unfold fouriermanWave; fun_prop) hν hh U U)
    (t : Ioc (0:ℝ) h) :
    let F := fouriermanUnweight U t.val
    let P := fouriermanPressureAmplitude μ (fun ξ => fouriermanWave (freq ξ).ofLp) F F
    ∀ n : ℕ, Integrable (fun ξ => ‖freq ξ‖^n * ‖F ξ‖) μ ∧ Integrable (fun ξ => ‖freq ξ‖^n * ‖P ξ‖) μ := by
  intro F P n
  have H := weighted_frequency_moments μ freq hm hsub hν hh f A U hfree hfix t
  exact ⟨ordinary_moment hm (Lp.aestronglyMeasurable F) n (H n),pressure_moments μ freq hm hsub F H n⟩

theorem fourierman_lattice_character (k : K) (x : X) :
    (𝐞 (inner ℝ (WithLp.toLp 2 (fun j => (k j : ℝ))) x) : ℂ) = mFourier k (fun j => (x j : UnitAddCircle)) :=
  lattice_character k x


end
end Mejor.Fourierman

#print axioms Mejor.Fourierman.fourierman_euclidean_spatial_smooth
#print axioms Mejor.Fourierman.fourierman_periodic_spatial_smooth

#print axioms Mejor.Fourierman.fourierman_euclidean_pressure_spatial_smooth
#print axioms Mejor.Fourierman.fourierman_periodic_pressure_spatial_smooth
