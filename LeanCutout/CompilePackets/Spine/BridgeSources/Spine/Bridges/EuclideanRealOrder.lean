import Spine.Bridges.EuclideanBessel
import Spine.Bridges.WR05C_L1

/-! Euclidean Sobolev spaces of every real order. The physical elements are tempered
distributions. The normalized spectrum has the usual Hilbert direct-sum norm, and its
unnormalized representative has the calibrated weighted Lebesgue norm. -/
namespace AttackOnStokes.Bridges.EuclideanSobolev
open MeasureTheory Set Filter FourierTransform SchwartzMap TemperedDistribution
open scoped ENNReal Topology SchwartzMap FourierTransform Real ContDiff BigOperators ComplexConjugate LineDeriv TemperedDistribution
noncomputable section
variable {d : ℕ}

abbrev TemperedField (d : ℕ) := Fin d → 𝓢'(Space d,ℂ)
def distDivergence (u : TemperedField d) : 𝓢'(Space d,ℂ) := ∑ i, ∂_{EuclideanSpace.single i (1 : ℝ)} (u i)
def coord (i : Fin d) (k : Space d) : ℂ := (k i : ℝ)
def dotFrequency (v : TemperedField d) : 𝓢'(Space d,ℂ) :=
  ∑ i, TemperedDistribution.smulLeftCLM ℂ (coord i) (v i)

theorem coord_growth (i : Fin d) : (coord i).HasTemperateGrowth :=
  Complex.ofRealCLM.hasTemperateGrowth.comp (EuclideanSpace.proj i).hasTemperateGrowth

theorem divergence_transform (u : TemperedField d) :
    𝓕 (distDivergence u) = (2 * π * Complex.I) • dotFrequency (fun i => 𝓕 (u i)) := by
  change (fourierCLM ℂ (𝓢'(Space d,ℂ))) (∑ i : Fin d, ∂_{EuclideanSpace.single i (1 : ℝ)} (u i)) = _
  rw [map_sum]
  simp only [fourierCLM_apply,TemperedDistribution.fourier_lineDerivOp_eq,← Finset.smul_sum]
  congr 1; apply Finset.sum_congr rfl; intro i _
  have h : (fun k : Space d => (inner ℝ k (EuclideanSpace.single i (1 : ℝ)) : ℂ)) = coord i := by
    funext k; simp [EuclideanSpace.inner_single_right,coord]
  rw [h]

theorem dot_multiply (s : ℝ) (u : TemperedField d) :
    dotFrequency (fun i => multiply s (u i)) = multiply s (dotFrequency u) := by
  unfold dotFrequency; rw [map_sum]
  apply Finset.sum_congr rfl; intro i _
  unfold multiply
  rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (symbol_growth _) (coord_growth _),
      TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (coord_growth _) (symbol_growth _),mul_comm]

theorem multiply_eq_zero (s : ℝ) (u : 𝓢'(Space d,ℂ)) : multiply s u = 0 ↔ u = 0 := by
  constructor
  · intro h; have H := congrArg (multiply (-s) : 𝓢'(Space d,ℂ) →L[ℂ] _) h
    simpa only [multiply_combine,add_neg_cancel,multiply_zero,map_zero] using H
  · rintro rfl; exact map_zero _

theorem regularized_coord_mem (i : Fin d) (b : Scalar d) :
    MemLp (fun k => (symbol (-2) k * coord i k) * b k) 2 volume := by
  apply (Lp.memLp b).norm.mono' (((symbol_growth (-2 : ℝ)).1.continuous.aestronglyMeasurable.mul
    (coord_growth i).1.continuous.aestronglyMeasurable).mul (Lp.memLp b).1)
  filter_upwards with k
  change ‖symbol (-2) k * coord i k * b k‖ ≤ ‖b k‖
  rw [norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  have hc : ‖coord i k‖ ≤ weight k := by
    simpa [coord] using (PiLp.norm_apply_le k i).trans (norm_le_weight k)
  simp only [norm_mul,symbol,show (-2 : ℝ) / 2 = -1 by norm_num,Real.rpow_neg_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (weight_pos k))]
  exact (inv_mul_le_one₀ (weight_pos k)).2 hc

theorem dot_regular_iff (b : Field d) : dotFrequency (fun i => dist (b i)) = 0 ↔ Transverse b := by
  classical
  let c (i : Fin d) := (regularized_coord_mem i (b i)).toLp _
  have e : multiply (-2) (dotFrequency (fun i => dist (b i))) = dist (∑ i, c i) := by
    rw [← dot_multiply]; unfold dotFrequency
    change _ = (Lp.toTemperedDistributionCLM ℂ volume 2) (∑ i, c i)
    rw [map_sum]
    apply Finset.sum_congr rfl; intro i _
    unfold multiply
    rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (symbol_growth _) (coord_growth _)]
    exact weighted_regular (b i) ((symbol_growth _).mul (coord_growth _)) (regularized_coord_mem i (b i))
  have hinj : Function.Injective (Lp.toTemperedDistributionCLM ℂ (volume : Measure (Space d)) 2) :=
    LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot
  rw [← multiply_eq_zero (-2),e]
  change ((Lp.toTemperedDistributionCLM ℂ volume 2) (∑ i, c i) = 0) ↔ _
  rw [map_eq_zero_iff _ hinj,Lp.eq_zero_iff_ae_eq_zero]
  have hi := ae_all_iff.mpr (fun i => (regularized_coord_mem i (b i)).coeFn_toLp)
  apply eventually_congr
  filter_upwards [Lp.coeFn_finsetSum Finset.univ c,hi] with k hk he
  change (↑↑(∑ i, c i) : Space d → ℂ) k = 0 ↔ _
  rw [hk,Finset.sum_apply]
  change ∀ i, (c i) k = symbol (-2) k * coord i k * b i k at he
  change (∑ i, (c i) k) = 0 ↔ _
  simp only [he,coord,mul_assoc,← Finset.mul_sum]
  have hs : symbol (-2) k ≠ 0 := by unfold symbol; exact_mod_cast (Real.rpow_pos_of_pos (weight_pos k) ((-2 : ℝ)/2)).ne'
  exact mul_eq_zero.trans (or_iff_right hs)

theorem physical_solenoidal (s : ℝ) (b : Field d) :
    distDivergence (fun i => potentialInverse s (b i)) = 0 ↔ Transverse b := by
  rw [← (fourierEquiv ℂ (𝓢'(Space d,ℂ))).map_eq_zero_iff]
  change 𝓕 (distDivergence _) = 0 ↔ _
  rw [divergence_transform]
  simp only [potentialInverse,fourier_fourierInv_eq,dot_multiply]
  have hπ : (2 * (π : ℂ) * Complex.I) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hz (v : 𝓢'(Space d,ℂ)) : (2 * (π : ℂ) * Complex.I) • v = 0 ↔ v = 0 := by
    constructor
    · intro h; ext1 φ
      have hh := congrArg (fun z : 𝓢'(Space d,ℂ) => z φ) h
      change (2 * (π : ℂ) * Complex.I) * v φ = 0 at hh
      exact (mul_eq_zero.mp hh).resolve_left hπ
    · rintro rfl; ext1 φ; exact mul_zero _
  rw [hz,multiply_eq_zero,dot_regular_iff]


theorem hermitian_closed (d : ℕ) : IsClosed {b : Field d | Hermitian b} := by
  have eqs (b : Field d) : Hermitian b ↔ ∀ i, hermitian d (b i) = b i := by
    apply forall_congr'; intro i
    constructor
    · intro h; exact Lp.ext ((hermitian_ae _).trans h)
    · intro h; have ha := hermitian_ae (b i); rw [h] at ha; exact ha.symm
  rw [show {b : Field d | Hermitian b} = ⋂ i, {b | hermitian d (b i) = b i} by ext b; simpa only [Set.mem_ofPred_eq,Set.mem_iInter] using eqs b]
  exact isClosed_iInter fun i => isClosed_eq ((hermitian d).continuous.comp (continuous_apply i)) (continuous_apply i)

theorem transverse_closed (d : ℕ) : IsClosed {b : Field d | Transverse b} := by
  have h : Continuous (fun b : Field d => dotFrequency (fun i => dist (b i))) := by
    apply continuous_finsetSum; intro i _
    exact (TemperedDistribution.smulLeftCLM ℂ (coord i)).continuous.comp ((Lp.toTemperedDistributionCLM ℂ volume 2).continuous.comp (continuous_apply i))
  have he : {b : Field d | Transverse b} = {b | dotFrequency (fun i => dist (b i)) = 0} := by
    ext b; exact (dot_regular_iff b).symm
  rw [he]; exact isClosed_eq h continuous_const

def ballCut (n : ℕ) (b : Scalar d) : Scalar d :=
  ((Lp.memLp b).indicator (Metric.isClosed_closedBall (x:=(0 : Space d)) (ε:=(n:ℝ))).measurableSet).toLp _

theorem ballCut_ae (n : ℕ) (b : Scalar d) :
    (ballCut n b : Space d → ℂ) =ᵐ[volume] fun k => if ‖k‖ ≤ n then b k else 0 := by
  have h := ((Lp.memLp b).indicator (Metric.isClosed_closedBall (x:=(0 : Space d)) (ε:=(n:ℝ))).measurableSet).coeFn_toLp
  filter_upwards [h] with k hk
  unfold ballCut
  rw [hk]; simp [Set.indicator,Metric.mem_closedBall]

theorem cut_preserves (n : ℕ) (b : Field d) (hb : Hermitian b ∧ Transverse b) :
    Hermitian (fun i => ballCut n (b i)) ∧ Transverse (fun i => ballCut n (b i)) := by
  constructor
  · intro i
    have hc := ballCut_ae n (b i)
    have hneg := (Measure.measurePreserving_neg (volume : Measure (Space d))).quasiMeasurePreserving.ae hc
    filter_upwards [hc,hneg,hb.1 i] with k hk hn hh
    simp only [hk,hn,norm_neg]
    split <;> simp_all
  · have hc := ae_all_iff.mpr (fun i => ballCut_ae n (b i))
    filter_upwards [hc,hb.2] with k hk hh
    by_cases hn : ‖k‖ ≤ n <;> simp [hk,hn,hh]

theorem ballCut_tendsto (b : Scalar d) : Tendsto (fun n => ballCut n b) atTop (𝓝 b) := by
  let err (n : ℕ) (k : Space d) := if ‖k‖ ≤ n then 0 else ‖b k‖ ^ 2
  have h (n : ℕ) : ‖ballCut n b - b‖ ^ 2 = ∫ k, err n k := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae; filter_upwards [Lp.coeFn_sub (ballCut n b) b,ballCut_ae n b] with k he hc
    rw [real_inner_self_eq_norm_sq,he]; change ‖(ballCut n b) k - b k‖ ^ 2 = _
    by_cases hn : ‖k‖ ≤ n <;> simp [hc,err,hn]
  have hconv := tendsto_integral_of_dominated_convergence (μ:=volume) (F:=err) (f:=fun _ => 0) (fun k => ‖b k‖ ^ 2)
    (fun n => (StronglyMeasurable.ite (measurableSet_le continuous_norm.measurable measurable_const) stronglyMeasurable_const ((Lp.stronglyMeasurable b).norm.pow 2)).aestronglyMeasurable)
    ((Lp.memLp b).integrable_norm_pow (p:=2) (by decide)) (fun n => .of_forall fun k => by dsimp [err]; split <;> simp)
    (.of_forall fun k => by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ⌈‖k‖⌉₊] with n hn
      simp [err,(Nat.le_ceil _).trans (Nat.cast_le.mpr hn)])
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have he := Real.continuous_sqrt.continuousAt.tendsto.comp hconv
  simpa only [integral_zero,Real.sqrt_zero,← h,Real.sqrt_sq (norm_nonneg _),Function.comp_def] using he


def extract (u : 𝓢'(Space d,ℂ)) : Scalar d := by
  classical
  exact if h : ∃ v : Scalar d, dist v = u then h.choose else 0

@[simp] theorem extract_dist (v : Scalar d) : extract (dist v) = v := by
  classical
  have h : ∃ w : Scalar d, dist w = dist v := ⟨v,rfl⟩
  have hi : Function.Injective (Lp.toTemperedDistributionCLM ℂ (volume : Measure (Space d)) 2) :=
    LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot
  rw [extract,dif_pos h]; apply hi; exact h.choose_spec

theorem extract_inverse (u : 𝓢'(Space d,ℂ)) : extract (𝓕⁻ u) = 𝓕⁻ (extract u) := by
  classical
  by_cases h : ∃ v : Scalar d, dist v = u
  · obtain ⟨v,rfl⟩ := h
    rw [show 𝓕⁻ (dist v) = dist (𝓕⁻ v) from Lp.fourierInv_toTemperedDistribution_eq _,extract_dist,extract_dist]
  · have hh : ¬∃ w : Scalar d, dist w = 𝓕⁻ u := by
      rintro ⟨w,hw⟩; apply h; use 𝓕 w
      exact (Lp.fourier_toTemperedDistribution_eq w).symm.trans ((congrArg (fun z : 𝓢'(Space d,ℂ) => 𝓕 z) hw).trans (fourier_fourierInv_eq _))
    simp only [extract,dif_neg h,dif_neg hh]
    exact (Lp.fourierTransformₗᵢ (Space d) ℂ).symm.map_zero.symm

def normalized (s : ℝ) (u : 𝓢'(Space d,ℂ)) : Scalar d := extract (multiply s (𝓕 u))

theorem normalized_inverse (s : ℝ) (b : Scalar d) : normalized s (potentialInverse s b) = b := by
  rw [normalized,potential_coordinates,extract_dist]

theorem inverse_normalized (s : ℝ) (u : 𝓢'(Space d,ℂ)) (h : finiteEnergy s u) :
    potentialInverse s (normalized s u) = u := by
  obtain ⟨b,_,h'⟩ := (potential_equiv s).surjOn h
  rw [← h',normalized_inverse]

abbrev CoeffHilbert (d : ℕ) := PiLp 2 (fun _ : Fin d => Scalar d)

def isPhysical (s : ℝ) (u : TemperedField d) : Prop :=
  (∀ i, finiteEnergy s (u i)) ∧ (∀ i, RealDistribution (u i)) ∧ distDivergence u = 0

def synthesize (s : ℝ) (b : CoeffHilbert d) : TemperedField d := fun i => potentialInverse s (b i)

def analyze (s : ℝ) (u : TemperedField d) : CoeffHilbert d := WithLp.toLp 2 (fun i => normalized s (u i))

theorem analyze_synthesize (s : ℝ) (b : CoeffHilbert d) : analyze s (synthesize s b) = b := by
  ext1 i; exact normalized_inverse s (b i)

theorem synthesize_analyze (s : ℝ) (u : TemperedField d) (hu : ∀ i, finiteEnergy s (u i)) :
    synthesize s (analyze s u) = u := funext (fun i => inverse_normalized s (u i) (hu i))

theorem physical_synthesize (s : ℝ) (b : CoeffHilbert d) :
    isPhysical s (synthesize s b) ↔ Hermitian b.ofLp ∧ Transverse b.ofLp := by
  rw [isPhysical]
  have hf : ∀ i, finiteEnergy s (synthesize s b i) := fun i => (potential_equiv s).mapsTo (Set.mem_univ _)
  rw [and_iff_right hf]
  exact and_congr (forall_congr' (fun i => physical_reality s (b i))) (physical_solenoidal s b.ofLp)

def physNormSq (r : ℝ) (u : TemperedField d) := ∑ i, ‖extract (𝓕⁻ (multiply r (𝓕 (u i))))‖ ^ 2
def specNormSq (s r : ℝ) (b : CoeffHilbert d) := ∑ i, ‖extract (multiply (r-s) (dist (b i)))‖ ^ 2

theorem specNorm_order (s : ℝ) (b : CoeffHilbert d) : specNormSq s s b = ‖b‖ ^ 2 := by
  simp only [specNormSq,sub_self,multiply_zero,extract_dist,PiLp.norm_sq_eq_of_L2]

theorem norm_synthesize (s r : ℝ) (b : CoeffHilbert d) : physNormSq r (synthesize s b) = specNormSq s r b := by
  unfold physNormSq specNormSq
  apply Finset.sum_congr rfl; intro i _
  simp only [synthesize,potentialInverse,fourier_fourierInv_eq,multiply_combine,extract_inverse]
  rw [show -s+r=r-s by ring]
  exact congrArg (fun n : ℝ => n^2) ((Lp.fourierTransformₗᵢ (Space d) ℂ).symm.norm_map _)

def nativeRealOrder (d : ℕ) (s : ℝ) : AttackOnStokes.Bridges.WR05C_L1.Context (TemperedField d) (CoeffHilbert d) where
  physical := {u | isPhysical s u}
  realCoeffs := {b | Hermitian b.ofLp}
  transverse := {b | Transverse b.ofLp}
  fourier := analyze s
  cutoff n b := WithLp.toLp 2 (fun i => ballCut n (b i))
  physicalNormSq := physNormSq
  coefficientNormSq := specNormSq s

theorem euclideanRealOrder (d : ℕ) (s : ℝ) :
    AttackOnStokes.Bridges.WR05C_L1.conclusion (nativeRealOrder d s) := by
  refine ⟨⟨⟨?_,?_,?_⟩,?_⟩,⟨?_,?_,?_⟩,?_⟩
  · intro u hu
    change Hermitian (analyze s u).ofLp ∧ Transverse (analyze s u).ofLp
    apply (physical_synthesize _ _).mp
    rw [synthesize_analyze s u hu.1]; exact hu
  · intro u hu v hv e
    simpa only [nativeRealOrder,synthesize_analyze s u hu.1,synthesize_analyze s v hv.1] using congrArg (synthesize s) e
  · intro b hb
    exact ⟨synthesize s b,(physical_synthesize s b).mpr hb,analyze_synthesize s b⟩
  · intro r u hu
    have H := norm_synthesize s r (analyze s u)
    rw [synthesize_analyze s u hu.1] at H
    exact H
  · exact (hermitian_closed d).preimage (PiLp.continuous_ofLp 2 _)
  · exact (transverse_closed d).preimage (PiLp.continuous_ofLp 2 _)
  · intro n b hb; exact cut_preserves n b.ofLp hb
  · intro b _
    exact (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp (tendsto_pi_nhds.mpr (fun i => ballCut_tendsto (b i)))
#print axioms euclideanRealOrder


/-- Unnormalized cycles-frequency coefficient of a normalized state at real order s. -/
def raw (s : ℝ) (b : Scalar d) (k : Space d) := symbol (-s) k * b k

/-- Its ordinary coefficient function defines the actual distributional Fourier transform. -/
theorem raw_fourier (s : ℝ) (b : Scalar d) (φ : 𝓢(Space d,ℂ)) :
    𝓕 (potentialInverse s b) φ = ∫ k, φ k * raw s b k := by
  simp only [potentialInverse,fourier_fourierInv_eq,multiply,dist,TemperedDistribution.smulLeftCLM_apply_apply,Lp.toTemperedDistribution_apply]
  apply integral_congr_ae; filter_upwards with k
  simp [symbol_growth,raw,smul_eq_mul,mul_left_comm,mul_comm,mul_assoc]

theorem symbol_sq (s : ℝ) (k : Space d) : ‖symbol s k‖ ^ 2 = weight k ^ s := by
  simp only [symbol,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos (weight_pos k) _),← Real.rpow_mul_natCast (weight_pos k).le]
  congr 1; push_cast; ring

theorem raw_sq (s : ℝ) (b : Scalar d) (k : Space d) :
    weight k ^ s * ‖raw s b k‖ ^ 2 = ‖b k‖ ^ 2 := by
  rw [raw,norm_mul,mul_pow,symbol_sq,Real.rpow_neg (weight_pos k).le,← mul_assoc,mul_inv_cancel₀ (Real.rpow_pos_of_pos (weight_pos k) s).ne',one_mul]

theorem raw_energy (s : ℝ) (b : CoeffHilbert d) :
    ‖b‖ ^ 2 = ∫ k, weight k ^ s * ∑ i, ‖raw s (b i) k‖ ^ 2 := by
  simp only [Finset.mul_sum,raw_sq,PiLp.norm_sq_eq_of_L2]
  rw [integral_finsetSum _ (fun i _ => (Lp.memLp (b i)).integrable_norm_pow (p:=2) (by decide))]
  apply Finset.sum_congr rfl; intro i _
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  exact integral_congr_ae (.of_forall fun _ => real_inner_self_eq_norm_sq _)

theorem weighted_mem_iff (s : ℝ) (g : Space d → ℂ) (hg : AEStronglyMeasurable g volume) :
    MemLp (fun k => symbol s k * g k) 2 volume ↔ Integrable (fun k => weight k ^ s * ‖g k‖ ^ 2) := by
  have hm : AEStronglyMeasurable (fun k => symbol s k * g k) volume := (symbol_growth s).1.continuous.aestronglyMeasurable.mul hg
  rw [memLp_two_iff_integrable_sq_norm hm]
  simp only [norm_mul,mul_pow,symbol_sq]

theorem raw_surjective (s : ℝ) (g : Space d → ℂ) (hg : AEStronglyMeasurable g volume)
    (hf : Integrable (fun k => weight k ^ s * ‖g k‖ ^ 2)) : ∃ b : Scalar d, raw s b =ᵐ[volume] g := by
  let h := (weighted_mem_iff s g hg).mpr hf
  use h.toLp _
  filter_upwards [h.coeFn_toLp] with k hk
  unfold raw; rw [hk,← mul_assoc,symbol_add,neg_add_cancel]
  simp [symbol]

end
end AttackOnStokes.Bridges.EuclideanSobolev
