import PriorityIdentities.FouriermanPressure

namespace Mejor.Fourierman
open MeasureTheory Set Filter FourierTransform UnitAddTorus
open scoped ENNReal FourierTransform Topology InnerProductSpace BoundedContinuousFunction ComplexConjugate
noncomputable section
variable {d : ℕ}
local notation "V" => EuclideanSpace ℂ (Fin d)

/-- Componentwise complex conjugation on physical vector values. -/
def fouriermanConj (d : ℕ) : EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin d) :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun _ : Fin d => Complex.conjLIE)

private theorem conj_apply (v : V) (j : Fin d) : fouriermanConj d v j = conj (v j) := rfl

private theorem conj_smul (c : ℂ) (v : V) :
    fouriermanConj d (c • v) = conj c • fouriermanConj d v := by
  apply PiLp.ext
  intro j
  simp only [conj_apply,PiLp.smul_apply,smul_eq_mul,map_mul]

private theorem inner_conj (v w : V) :
    inner ℂ (fouriermanConj d v) (fouriermanConj d w) = conj (inner ℂ v w) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply,conj_apply,map_sum,map_mul]

private theorem conj_projection (v w : V) :
    fouriermanConj d ((ℂ ∙ w)ᗮ.starProjection v) =
      (ℂ ∙ -(fouriermanConj d w))ᗮ.starProjection (fouriermanConj d v) := by
  simp only [Submodule.starProjection_orthogonal_val,Submodule.starProjection_singleton,map_sub,
    conj_smul,map_div₀,← inner_conj,LinearIsometryEquiv.norm_map,RCLike.conj_ofReal,norm_neg,inner_neg_left,neg_div,neg_smul,smul_neg,neg_neg]

private theorem conj_heat_symbol (w a b : V) (l : ℝ) :
    fouriermanConj d (Real.exp (-l*‖w‖^2) • ((Complex.I*inner ℂ w a) • (ℂ ∙ w)ᗮ.starProjection b)) =
    Real.exp (-l*‖-(fouriermanConj d w)‖^2) •
      ((Complex.I*inner ℂ (-(fouriermanConj d w)) (fouriermanConj d a)) •
        (ℂ ∙ -(fouriermanConj d w))ᗮ.starProjection (fouriermanConj d b)) := by
  simp only [map_smul,conj_smul,conj_projection,norm_neg,LinearIsometryEquiv.norm_map,
    inner_neg_left,inner_conj,map_mul,Complex.conj_I,neg_mul,mul_neg]

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableNeg G]
    (μ : Measure G) [μ.IsNegInvariant]

private def reflect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (C : E ≃ₗᵢ[ℝ] E)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : Lp E p μ →L[ℝ] Lp E p μ :=
  C.toContinuousLinearEquiv.toContinuousLinearMap.compLpL p μ ∘L
    (Lp.compMeasurePreservingₗᵢ ℝ (fun x : G => -x) (Measure.measurePreserving_neg μ)).toContinuousLinearMap

private theorem reflect_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (C : E ≃ₗᵢ[ℝ] E)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (F : Lp E p μ) : reflect μ C p F =ᵐ[μ] fun ξ => C (F (-ξ)) := by
  let mp := Measure.measurePreserving_neg μ
  have ha := Lp.coeFn_compMeasurePreserving F mp
  exact (C.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL _).trans (ha.fun_comp C)

private theorem reflect_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (C : E ≃ₗᵢ[ℝ] E)
    (F : Lp E 1 μ) : ‖reflect μ C 1 F‖ = ‖F‖ := by
  rw [L1.norm_eq_integral_norm,L1.norm_eq_integral_norm]
  calc
    _ = ∫ ξ, ‖F (-ξ)‖ ∂μ := integral_congr_ae ((reflect_ae μ C 1 F).mono fun ξ he => by rw [he,C.norm_map])
    _ = _ := integral_neg_eq_self (fun ξ => ‖F ξ‖) μ


variable [MeasurableAdd₂ G] [SFinite μ] [μ.IsAddRightInvariant] [μ.IsAddLeftInvariant]
    (wave : G → EuclideanSpace ℂ (Fin d)) (hw : Measurable wave)
    (hreal : ∀ ξ, wave (-ξ) = -(fouriermanConj d (wave ξ)))

include hreal in
private theorem reflect_heat {b : ℝ} (hb : 0 < b) (F H : Lp V 1 μ) :
    reflect μ (fouriermanConj d) 1 (fouriermanHeatL1Bilinear μ wave hw b hb F H) =
      fouriermanHeatL1Bilinear μ wave hw b hb (reflect μ (fouriermanConj d) 1 F) (reflect μ (fouriermanConj d) 1 H) := by
  let C := fouriermanConj d
  let J := reflect μ C 1
  let B := fouriermanHeatL1Bilinear μ wave hw b hb
  have negmp := (Measure.measurePreserving_neg μ).quasiMeasurePreserving
  apply Lp.ext
  filter_upwards [reflect_ae μ C 1 (B F H),negmp.ae (fourierman_heatL1Bilinear_ae μ wave hw b hb F H),
    fourierman_heatL1Bilinear_ae μ wave hw b hb (J F) (J H)] with ξ he hl hr
  change B F H (-ξ) = _ at hl
  change J (B F H) ξ = B (J F) (J H) ξ
  rw [he,hl,hr]
  unfold fouriermanProjectedHeatConvolution
  let K := fun (q a z : V) => Real.exp (-b*‖q‖^2) • ((Complex.I*inner ℂ q a) • (ℂ ∙ q)ᗮ.starProjection z)
  let integrand := fun y => K (wave (-ξ)) (F y) (H (-ξ-y))
  change C (∫ y, integrand y ∂μ) = ∫ y, K (wave ξ) (J F y) (J H (ξ-y)) ∂μ
  refine (C.toLinearIsometry.integral_comp_comm (μ := μ) integrand).symm.trans ?_
  change (∫ y, C (integrand y) ∂μ) = _
  rw [← integral_neg_eq_self (fun y => C (integrand y)) μ]
  have submp := (Measure.measurePreserving_sub_left μ ξ).quasiMeasurePreserving
  apply integral_congr_ae
  filter_upwards [reflect_ae μ C 1 F,submp.ae (reflect_ae μ C 1 H)] with y hf hg
  change J F y = _ at hf
  change J H (ξ-y) = _ at hg
  rw [hf,hg]
  have hw' : -(C (wave (-ξ))) = wave ξ := by simpa only [neg_neg] using (hreal (-ξ)).symm
  have hs : -ξ - -y = -(ξ-y) := by abel
  rw [← hw']
  simpa only [integrand,K,hs,C] using conj_heat_symbol (wave (-ξ)) (F (-y)) (H (-ξ - -y)) b


include hreal in
/-- Conjugate-symmetric data select a conjugate-symmetric velocity on the
entire quantitative restart, also past the former physical endpoint. -/
theorem fourierman_restart_hermitian {ν h M : ℝ} (hν : 0 < ν) (hh : 0 ≤ h)
    (hsmall : (h^(1/4:ℝ) / Real.sqrt ν * Real.pi) * M ≤ 1/8)
    (f : G → V) (hf : ∀ᵐ ξ ∂μ, fouriermanConj d (f (-ξ)) = f ξ)
    (A U : FouriermanPath h (Lp V 1 μ)) (ha : ‖A‖ ≤ M) (hu : ‖U‖ ≤ 2*M)
    (hfree : ∀ r : Ioc (0:ℝ) h, ⇑(A r) =ᵐ[μ] fun ξ => r.val^(1/4:ℝ) • (Real.exp (-(ν*r*‖wave ξ‖^2)) • f ξ))
    (hfix : U = A - fouriermanPathDuhamel μ wave hw hν hh U U)
    (t : Ioc (0:ℝ) h) : ∀ᵐ ξ ∂μ, fouriermanConj d (fouriermanUnweight U t.val (-ξ)) = fouriermanUnweight U t.val ξ := by
  let C := fouriermanConj d
  let J := reflect μ C 1
  let W := J.compLeftContinuousBounded (Ioc (0:ℝ) h) U
  have negmp := (Measure.measurePreserving_neg μ).quasiMeasurePreserving
  have heat (r : Ioc (0:ℝ) h) : J (A r) = A r := by
    apply Lp.ext
    filter_upwards [reflect_ae μ C 1 (A r),negmp.ae (hfree r),hfree r,hf] with ξ he hn hp hd
    change A r (-ξ) = _ at hn
    rw [he,hn,hp,hreal ξ,norm_neg,LinearIsometryEquiv.norm_map,map_smul,map_smul]
    rw [show C (f (-ξ)) = f ξ from hd]
  have unweight (r : ℝ) : fouriermanUnweight W r = J (fouriermanUnweight U r) := by
    unfold fouriermanUnweight
    split
    · rw [map_smul]; rfl
    · exact (map_zero J).symm
  have freeJ (t : Ioc (0:ℝ) h) : J (fouriermanUnweight A t.val) = fouriermanUnweight A t.val := by
    simp only [fouriermanUnweight,dif_pos t.property,map_smul,heat]
  have wfix : W = A - fouriermanPathDuhamel μ wave hw hν hh W W := by
    apply (fourierman_mild_iff_elapsed μ wave hw hν hh A W).2
    intro τ
    let conv := fun (P : FouriermanPath h (Lp V 1 μ)) (r : ℝ) => fouriermanLaggedConvection μ wave hw hν τ.val (fouriermanUnweight P) (fouriermanUnweight P) r
    have hc (r : ℝ) : J (conv U r) = conv W r := by
      unfold conv fouriermanLaggedConvection
      split
      · simp only [unweight]
        apply reflect_heat μ wave hw hreal
      · exact map_zero J
    have hi := (fourierman_elapsed_duhamel μ wave hw hν hh U U τ).1
    have he := (fourierman_mild_iff_elapsed μ wave hw hν hh A U).mp hfix τ
    change fouriermanUnweight U τ.val = fouriermanUnweight A τ.val - ∫ r in (0:ℝ)..τ.val, conv U r at he
    rw [unweight,he,map_sub,freeJ]
    congr 1
    refine (J.intervalIntegral_comp_comm (f := conv U) hi).symm.trans ?_
    exact intervalIntegral.integral_congr (fun r _ => hc r)
  have hW : ‖W‖ ≤ 2*M := by
    apply (BoundedContinuousFunction.norm_le ((norm_nonneg U).trans hu)).mpr
    intro r
    exact (reflect_norm μ C (U r)).le.trans ((U.norm_coe_le_norm r).trans hu)
  obtain ⟨_,_,unique⟩ := fourierman_mild_path_existsUnique μ wave hw hν hh A ha hsmall
  have eqU := (unique W ⟨hW,wfix⟩).trans (unique U ⟨hu,hfix⟩).symm
  have eqJ : J (fouriermanUnweight U t.val) = fouriermanUnweight U t.val := (unweight t.val).symm.trans (congrArg (fun P => fouriermanUnweight P t.val) eqU)
  have he := (reflect_ae μ C 1 (fouriermanUnweight U t.val)).symm
  change (fun ξ => C (fouriermanUnweight U t.val (-ξ))) =ᵐ[μ] ⇑(J (fouriermanUnweight U t.val)) at he
  rwa [eqJ] at he


omit [SFinite μ] [μ.IsAddRightInvariant] in
include hreal in
/-- The order-zero pressure multiplier preserves conjugate symmetry.
The integral representation gives this identity at each frequency. -/
theorem fourierman_pressure_hermitian (F H : G → V)
    (hF : ∀ᵐ y ∂μ, fouriermanConj d (F (-y)) = F y)
    (hH : ∀ᵐ y ∂μ, fouriermanConj d (H (-y)) = H y) (ξ : G) :
    conj (fouriermanPressureAmplitude μ wave F H (-ξ)) = fouriermanPressureAmplitude μ wave F H ξ := by
  let C := fouriermanConj d
  let P (w a b : V) := -(inner ℂ w a * inner ℂ w b / ((‖w‖ ^ 2 : ℝ) : ℂ))
  have hs (w a b : V) : conj (P w a b) = P (-(C w)) (C a) (C b) := by
    simp only [P,C,map_neg,map_div₀,map_mul,Complex.conj_ofReal,norm_neg,
      LinearIsometryEquiv.norm_map,inner_neg_left,neg_mul, mul_neg,neg_neg,inner_conj]
  let g := fun y => P (wave (-ξ)) (F y) (H (-ξ-y))
  change Complex.conjLIE (∫ y, g y ∂μ) = ∫ y, P (wave ξ) (F y) (H (ξ-y)) ∂μ
  refine (Complex.conjLIE.toLinearIsometry.integral_comp_comm (μ := μ) g).symm.trans ?_
  change (∫ y, Complex.conjLIE (g y) ∂μ) = _
  rw [← integral_neg_eq_self (fun y => Complex.conjLIE (g y)) μ]
  apply integral_congr_ae
  have submp := (Measure.measurePreserving_sub_left μ ξ).quasiMeasurePreserving
  filter_upwards [hF,submp.ae hH] with y hf hg
  change C (H (-(ξ-y))) = H (ξ-y) at hg
  change conj (P (wave (-ξ)) (F (-y)) (H (-ξ - -y))) = _
  rw [hs,show -ξ - -y = -(ξ-y) by abel,hg,show C (F (-y)) = F y from hf]
  rw [show -(C (wave (-ξ))) = wave ξ by simpa only [neg_neg] using (hreal (-ξ)).symm]

open scoped SchwartzMap
local notation "X" => EuclideanSpace ℝ (Fin d)
local notation "K" => Fin d → ℤ
local notation "T" => UnitAddTorus (Fin d)

private theorem fourier_conjugate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (C : E ≃ₗᵢ[ℝ] E) (hc : ∀ (c : ℂ) (z : E), C (c • z) = conj c • C z)
    (u : X → E) (ξ : X) : C (𝓕 u (-ξ)) = 𝓕 (fun x => C (u x)) ξ := by
  rw [Real.fourier_eq,Real.fourier_eq]
  refine (C.toLinearIsometry.integral_comp_comm (μ := volume) _).symm.trans ?_
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  simp only [inner_neg_right,neg_neg,Circle.smul_def,AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]
  exact hc _ _

/-- At every spatial point, inverse synthesis of a Hermitian amplitude
takes values in the real subspace. Applies to vector velocity and scalar pressure. -/
theorem fourierman_inverse_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (C : E ≃ₗᵢ[ℝ] E) (hc : ∀ (c : ℂ) (z : E), C (c • z) = conj c • C z)
    (f : X → E) (hf : ∀ᵐ ξ ∂volume, C (f (-ξ)) = f ξ) (x : X) :
    C (𝓕⁻ f x) = 𝓕⁻ f x := by
  rw [Real.fourierInv_eq]
  let g := fun ξ : X => Real.fourierChar (inner ℝ ξ x) • f ξ
  refine (C.toLinearIsometry.integral_comp_comm (μ := volume) g).symm.trans ?_
  change (∫ ξ, C (g ξ)) = _
  rw [← integral_neg_eq_self (fun ξ => C (g ξ)) volume]
  apply integral_congr_ae
  filter_upwards [hf] with ξ he
  simp only [g,inner_neg_left,AddChar.map_neg_eq_inv,Circle.smul_def,hc,Circle.coe_inv_eq_conj,
    Complex.conj_conj,he]

/-- Strong L² approximation transports Fourier conjugate reflection through
Plancherel. This covers finite-energy real data without velocity L¹ decay. -/
theorem fourierman_plancherel_hermitian (u : Lp V 2 (volume : Measure X))
    (hu : ∀ᵐ x ∂volume, fouriermanConj d (u x) = u x) :
    ∀ᵐ ξ ∂volume, fouriermanConj d ((𝓕 u : Lp V 2 volume) (-ξ)) = (𝓕 u : Lp V 2 volume) ξ := by
  let C := fouriermanConj d
  let L := C.toContinuousLinearEquiv.toContinuousLinearMap
  let J := reflect (volume : Measure X) C 2
  let P := L.compLpL 2 (volume : Measure X)
  let FT := Lp.fourierTransformₗᵢ X V
  have hc : ∀ v : Lp V 2 (volume : Measure X), J (FT v) = FT (P v) := by
    intro v
    apply (SchwartzMap.denseRange_toLpCLM (E := X) (F := V) (μ := volume) (p := 2) (by norm_num)).induction_on (p := fun v => J (FT v) = FT (P v)) v
    · exact isClosed_eq (J.continuous.comp FT.continuous) (FT.continuous.comp P.continuous)
    · intro φ
      let g := SchwartzMap.postcompCLM L φ
      have hP : P (φ.toLp 2 volume) = g.toLp 2 volume := by
        apply Lp.ext
        filter_upwards [L.coeFn_compLpL (φ.toLp 2 volume),φ.coeFn_toLp 2 volume,g.coeFn_toLp 2 volume] with x he hf hg
        exact he.trans ((congrArg L hf).trans hg.symm)
      change J (𝓕 (φ.toLp 2 volume)) = 𝓕 (P (φ.toLp 2 volume))
      rw [hP,SchwartzMap.toLp_fourier_eq,SchwartzMap.toLp_fourier_eq]
      apply Lp.ext
      have hn := (Measure.measurePreserving_neg (volume : Measure X)).quasiMeasurePreserving
      filter_upwards [reflect_ae volume C 2 ((𝓕 φ : 𝓢(X,V)).toLp 2 volume),
        hn.ae ((𝓕 φ : 𝓢(X,V)).coeFn_toLp 2 volume),(𝓕 g : 𝓢(X,V)).coeFn_toLp 2 volume] with ξ he hf hg
      exact he.trans ((congrArg C hf).trans ((fourier_conjugate C conj_smul φ ξ).trans hg.symm))
  have eqU : P u = u := Lp.ext ((L.coeFn_compLpL u).trans hu)
  have he := hc u
  rw [eqU] at he
  have h := (reflect_ae volume C 2 (FT u)).symm
  change _ =ᵐ[volume] ⇑(J (FT u)) at h
  rw [he] at h
  exact h

section TorusReality
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem fourierman_torus_coeff_hermitian (u : T → V) (hu : ∀ᵐ x ∂volume, fouriermanConj d (u x) = u x)
    (k : K) : fouriermanConj d (mFourierCoeff u (-k)) = mFourierCoeff u k := by
  unfold mFourierCoeff
  rw [neg_neg]
  refine ((fouriermanConj d).toLinearIsometry.integral_comp_comm (μ := volume) _).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [hu] with x he
  change fouriermanConj d (mFourier k x • u x) = _
  rw [conj_smul,he,mFourier_neg]

private theorem torus_series_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (C : E ≃ₗᵢ[ℝ] E) (hc : ∀ (c : ℂ) (z : E), C (c • z) = conj c • C z)
    (F : K → E) (hF : ∀ k, C (F (-k)) = F k) (x : T) (z : E)
    (hs : HasSum (fun k : K => mFourier k x • F k) z) : C z = z := by
  have h := C.toContinuousLinearEquiv.toContinuousLinearMap.hasSum hs
  have h' := (Equiv.neg K).hasSum_iff.mpr h
  apply h'.unique
  apply hs.congr_fun
  intro k
  change C (mFourier (-k) x • F (-k)) = mFourier k x • F k
  rw [hc,mFourier_neg,Complex.conj_conj,hF]

/-- A normally convergent periodic Hermitian series is real at every point. -/
theorem fourierman_periodic_synthesis_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (C : E ≃ₗᵢ[ℝ] E) (hc : ∀ (c : ℂ) (z : E), C (c • z) = conj c • C z)
    (F : Lp E 1 (Measure.count : Measure K)) (hF : ∀ᵐ k ∂Measure.count, C (F (-k)) = F k) (x : T) :
    C (fouriermanPeriodicSynthesis F x) = fouriermanPeriodicSynthesis F x :=
  torus_series_real C hc _ (Measure.ae_count_iff.mp hF) x _ (fourierman_periodic_synthesis_hasSum F x)

private theorem wave_conj_neg (k : Fin d → ℝ) :
    fouriermanWave (-k) = -(fouriermanConj d (fouriermanWave k)) := by
  apply PiLp.ext
  intro j
  change (2 * Real.pi : ℝ) • ((-(k j) : ℝ) : ℂ) = -conj ((2 * Real.pi : ℝ) • (k j : ℂ))
  simp [Complex.real_smul,map_ofNat]

private theorem scalar_anti (c z : ℂ) : Complex.conjLIE (c • z) = conj c • Complex.conjLIE z := map_mul (starRingEnd ℂ) c z

/-- At every time of the native restart from real periodic data, the
synthesized velocity and the Haar-normalized pressure have real values. -/
theorem fourierman_torus_real_restart {ν M : ℝ} (hν : 0 < ν)
    (u : T → V) (hu : ∀ᵐ x ∂volume, fouriermanConj d (u x) = u x)
    (A U : FouriermanPath (fouriermanRestartTime ν M) (Lp V 1 (Measure.count : Measure K)))
    (ha : ‖A‖ ≤ M) (hU : ‖U‖ ≤ 2*M)
    (heat : ∀ r : Ioc (0:ℝ) (fouriermanRestartTime ν M), ⇑(A r) =ᵐ[Measure.count] fun k : K =>
      r.val^(1/4:ℝ) • (Real.exp (-(ν*r*‖fouriermanWave (fun j => (k j : ℝ))‖^2)) • mFourierCoeff u k))
    (hfix : U = A - fouriermanPathDuhamel Measure.count (fun k : K => fouriermanWave (fun j => (k j : ℝ)))
      (measurable_of_countable _) hν (fourierman_restart_time_pos hν ((norm_nonneg A).trans ha)).le U U)
    (r : Ioc (0:ℝ) (fouriermanRestartTime ν M)) :
    let F := fouriermanUnweight U r.val
    let a := fouriermanPressureAmplitude Measure.count (fun k : K => fouriermanWave (fun j => (k j : ℝ))) F F
    (∀ x, fouriermanConj d (fouriermanPeriodicSynthesis F x) = fouriermanPeriodicSynthesis F x) ∧
    ∃ (p : C(T,ℂ)) (c : ℂ), (∫ x, p x) = 0 ∧ (∀ x, HasSum (fun k : K => mFourier k x • a k) (p x + c)) ∧
      ∀ x, conj (p x) = p x := by
  intro F a
  let wave := fun k : K => fouriermanWave (fun j => (k j : ℝ))
  have waveSym (k : K) : wave (-k) = -fouriermanConj d (wave k) := by
    unfold wave
    rw [← wave_conj_neg]
    apply congrArg fouriermanWave
    funext j
    exact Int.cast_neg (k j)
  have hF := fourierman_restart_hermitian Measure.count wave (measurable_of_countable _) waveSym hν _
    (fourierman_restart_time_small hν ((norm_nonneg A).trans ha)) (mFourierCoeff u)
    (Eventually.of_forall (fourierman_torus_coeff_hermitian u hu)) A U ha hU heat hfix r
  obtain ⟨p,c,hp,hs⟩ := fourierman_periodic_pressure_readout F F
  have hpSym := fourierman_pressure_hermitian Measure.count wave waveSym F F hF hF
  have hraw (x : T) : conj (p x + c) = p x + c := torus_series_real Complex.conjLIE scalar_anti a hpSym x _ (hs x)
  have he : (∫ x, p x + c) = c := by
    rw [integral_add (p.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (integrable_const c),hp]
    simp
  have hc : conj c = c := by
    calc
      _ = Complex.conjLIE (∫ x, p x + c) := by rw [he]; rfl
      _ = ∫ x, conj (p x + c) := (Complex.conjLIE.toLinearIsometry.integral_comp_comm (μ := volume) _).symm
      _ = c := (integral_congr_ae (Eventually.of_forall hraw)).trans he
  refine ⟨fourierman_periodic_synthesis_real _ conj_smul F hF,p,c,hp,hs,fun x => ?_⟩
  have hx := hraw x
  rw [map_add,hc] at hx
  exact add_right_cancel hx
end TorusReality

/-- Finite-energy real data on the whole space yield real pointwise inverse
velocity and real pressure in the origin gauge on the full restart. -/
theorem fourierman_euclidean_real_restart {ν M : ℝ} (hν : 0 < ν)
    (u : Lp V 2 (volume : Measure X)) (hu : ∀ᵐ x ∂volume, fouriermanConj d (u x) = u x)
    (A U : FouriermanPath (fouriermanRestartTime ν M) (Lp V 1 (volume : Measure X)))
    (ha : ‖A‖ ≤ M) (hU : ‖U‖ ≤ 2*M)
    (heat : ∀ r : Ioc (0:ℝ) (fouriermanRestartTime ν M), ⇑(A r) =ᵐ[volume] fun ξ : X =>
      r.val^(1/4:ℝ) • (Real.exp (-(ν*r*‖fouriermanWave ξ.ofLp‖^2)) • (𝓕 u : Lp V 2 volume) ξ))
    (hfix : U = A - fouriermanPathDuhamel volume (fun ξ : X => fouriermanWave ξ.ofLp)
      (by unfold fouriermanWave; fun_prop) hν (fourierman_restart_time_pos hν ((norm_nonneg A).trans ha)).le U U)
    (r : Ioc (0:ℝ) (fouriermanRestartTime ν M)) :
    let F := fouriermanUnweight U r.val
    let a := fouriermanPressureAmplitude volume (fun ξ : X => fouriermanWave ξ.ofLp) F F
    (∀ x, fouriermanConj d (𝓕⁻ (F : X → V) x) = 𝓕⁻ (F : X → V) x) ∧
    ∃ p : X →ᵇ ℂ, p 0 = 0 ∧ (∀ x, p x = 𝓕⁻ a x - 𝓕⁻ a 0) ∧ ∀ x, conj (p x) = p x := by
  intro F a
  let wave := fun ξ : X => fouriermanWave ξ.ofLp
  have hF := fourierman_restart_hermitian volume wave (by unfold wave fouriermanWave; fun_prop)
    (fun ξ => wave_conj_neg ξ.ofLp) hν _ (fourierman_restart_time_small hν ((norm_nonneg A).trans ha))
    (⇑(𝓕 u : Lp V 2 volume)) (fourierman_plancherel_hermitian u hu) A U ha hU heat hfix r
  obtain ⟨p,hp,hs,_⟩ := fourierman_euclidean_pressure_readout F F
  have hpSym := fourierman_pressure_hermitian volume wave (fun ξ => wave_conj_neg ξ.ofLp) F F hF hF
  have realP (x : X) : conj (𝓕⁻ a x) = 𝓕⁻ a x := fourierman_inverse_real Complex.conjLIE scalar_anti a (Eventually.of_forall hpSym) x
  exact ⟨fourierman_inverse_real _ conj_smul F hF,p,hp,hs,fun x => by rw [hs,map_sub,realP,realP]⟩

end
end Mejor.Fourierman

#print axioms Mejor.Fourierman.fourierman_restart_hermitian
#print axioms Mejor.Fourierman.fourierman_pressure_hermitian
#print axioms Mejor.Fourierman.fourierman_plancherel_hermitian
#print axioms Mejor.Fourierman.fourierman_torus_coeff_hermitian
#print axioms Mejor.Fourierman.fourierman_torus_real_restart
#print axioms Mejor.Fourierman.fourierman_euclidean_real_restart
