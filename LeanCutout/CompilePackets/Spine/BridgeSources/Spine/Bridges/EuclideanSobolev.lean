import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Spine.Bridges.FourierScale
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! The all-order Bessel scale on Euclidean space, with cycle frequencies and the
physical factor 4π². The projective topology uses actual L² Bessel potentials.
Distributional divergence and Fourier inversion are tested against Schwartz functions. -/

namespace AttackOnStokes.Bridges.EuclideanSobolev
open MeasureTheory Set Filter FourierTransform SchwartzMap TemperedDistribution
open scoped ENNReal Topology SchwartzMap FourierTransform Real ContDiff BigOperators ComplexConjugate LineDeriv TemperedDistribution
noncomputable section
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Scalar (d : ℕ) := Lp ℂ 2 (volume : Measure (Space d))


variable {d : ℕ}
private abbrev cj := Complex.conjCLE.toContinuousLinearMap

def conjugate (d : ℕ) : Scalar d →L[ℝ] Scalar d := cj.compLpL 2 volume

def hermitian (d : ℕ) : Scalar d →L[ℝ] Scalar d :=
  (conjugate d).comp (Lp.compMeasurePreservingₗᵢ ℝ (fun x : Space d => -x) (Measure.measurePreserving_neg volume)).toContinuousLinearMap

theorem conjugate_ae (b : Scalar d) : (conjugate d b : Space d → ℂ) =ᵐ[volume] fun k => conj (b k) :=
  cj.coeFn_compLpL b

theorem hermitian_ae (b : Scalar d) : (hermitian d b : Space d → ℂ) =ᵐ[volume] fun k => conj (b (-k)) := by
  let r := Lp.compMeasurePreserving (fun x : Space d => -x) (Measure.measurePreserving_neg volume) b
  filter_upwards [conjugate_ae r,Lp.coeFn_compMeasurePreserving b (Measure.measurePreserving_neg volume)] with x hx hr
  exact hx.trans (congrArg conj hr)

theorem conjugation_fourier (a : Scalar d) : 𝓕 (conjugate d a) = hermitian d (𝓕 a) := by
  apply DenseRange.induction_on (p:=fun f : Scalar d => 𝓕 (conjugate d f) = hermitian d (𝓕 f))
    (SchwartzMap.denseRange_toLpCLM (E:=Space d) (F:=ℂ) (p:=2) (μ:=volume) ENNReal.ofNat_ne_top) a
  · exact isClosed_eq ((Lp.fourierTransformₗᵢ (Space d) ℂ).continuous.comp (conjugate d).continuous)
      ((hermitian d).continuous.comp (Lp.fourierTransformₗᵢ (Space d) ℂ).continuous)
  intro φ
  change 𝓕 (conjugate d (φ.toLp 2 volume)) = hermitian d (𝓕 (φ.toLp 2 volume))
  have post : conjugate d (φ.toLp 2 volume) = (φ.postcompCLM cj).toLp 2 volume := by
    apply Lp.ext
    filter_upwards [conjugate_ae (φ.toLp 2 volume),φ.coeFn_toLp 2 volume,(φ.postcompCLM cj).coeFn_toLp 2 volume] with x h hf hg
    rw [h,hf,hg]; rfl
  rw [post]; simp only [SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  let φc := 𝓕 (φ.postcompCLM cj)
  have he := (Measure.measurePreserving_neg (volume : Measure (Space d))).quasiMeasurePreserving.ae ((𝓕 φ).coeFn_toLp 2 volume)
  filter_upwards [φc.coeFn_toLp 2 volume,hermitian_ae ((𝓕 φ).toLp 2 volume),he] with k hl hr hk
  rw [hl,hr]
  have hκ : (((𝓕 φ : 𝓢(Space d, ℂ)).toLp 2 volume : Scalar d) : Space d → ℂ) (-k) = (𝓕 φ : 𝓢(Space d, ℂ)) (-k) := hk
  rw [hκ]
  change (∫ x, Real.fourierChar (-inner ℝ x k) • cj (φ x)) = cj (∫ x, Real.fourierChar (-inner ℝ x (-k)) • φ x)
  rw [← cj.integral_comp_comm ((Real.fourierIntegral_convergent_iff (-k)).2 φ.integrable)]
  apply integral_congr_ae; filter_upwards with x
  simp [cj,Circle.smul_def,Circle.starRingEnd_addChar]

theorem real_iff_hermitian (a : Scalar d) : ((∀ᵐ x, conj (a x) = a x)) ↔ ∀ᵐ k, conj (𝓕 a (-k)) = 𝓕 a k := by
  have re : conjugate d a = a ↔ ∀ᵐ x, conj (a x) = a x := by
    constructor
    · intro h; have ha := conjugate_ae a; rw [h] at ha; exact ha.symm
    · intro h; exact Lp.ext ((conjugate_ae a).trans h)
  have im : hermitian d (𝓕 a) = 𝓕 a ↔ ∀ᵐ k, conj (𝓕 a (-k)) = 𝓕 a k := by
    constructor
    · intro h; have ha := hermitian_ae (𝓕 a); rw [h] at ha; exact ha.symm
    · intro h; exact Lp.ext ((hermitian_ae _).trans h)
  rw [← re,← im,← conjugation_fourier]
  exact (Lp.fourierTransformₗᵢ (Space d) ℂ).injective.eq_iff.symm


abbrev Field (d : ℕ) := Fin d → Scalar d
abbrev fourierField (a : Field d) : Field d := fun i => 𝓕 (a i)
abbrev inverseField (b : Field d) : Field d := fun i => 𝓕⁻ (b i)

def weight (k : Space d) : ℝ := 1 + 4 * π ^ 2 * ‖k‖ ^ 2

theorem norm_le_weight (k : Space d) : ‖k‖ ≤ weight k := by
  unfold weight
  nlinarith [mul_le_mul_of_nonneg_right FourierScale.one_le_four_pi_sq (sq_nonneg ‖k‖),sq_nonneg (‖k‖ - 1)]

def level (s : ℝ) (b : Scalar d) (k : Space d) : ℂ := (weight k ^ (s / 2) : ℝ) • b k

def AllOrders (b : Field d) : Prop := ∀ (m : ℕ) i, MemLp (level (m : ℝ) (b i)) 2 volume

abbrev dist (a : Scalar d) : 𝓢'(Space d, ℂ) := Lp.toTemperedDistribution a

def divergence (a : Field d) : 𝓢'(Space d, ℂ) := ∑ i, ∂_{EuclideanSpace.single i (1 : ℝ)} (dist (a i))

def Hermitian (b : Field d) : Prop := ∀ i, ∀ᵐ k, conj (b i (-k)) = b i k

def Transverse (b : Field d) : Prop := ∀ᵐ k, ∑ i, (k i : ℂ) * b i k = 0

def RealField (a : Field d) : Prop := ∀ i, ∀ᵐ x, conj (a i x) = a i x

theorem real_fourier_iff (a : Field d) : RealField a ↔ Hermitian (fourierField a) := forall_congr' fun i => real_iff_hermitian (a i)

theorem weighted_regular (b : Scalar d) {m : Space d → ℂ} (hm : m.HasTemperateGrowth)
    (h : MemLp (fun k => m k * b k) 2 volume) :
    TemperedDistribution.smulLeftCLM ℂ m (dist b) = dist (h.toLp _) := by
  ext1 φ
  simp only [TemperedDistribution.smulLeftCLM_apply_apply, dist, Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with k hk
  simp [hk,hm,smul_eq_mul,mul_left_comm,mul_comm,mul_assoc]

theorem coordinate_mem (b : Field d) (h : AllOrders b) (i : Fin d) :
    MemLp (fun k : Space d => (k i : ℂ) * b i k) 2 volume := by
  apply (h 2 i).norm.mono' (by exact (Complex.continuous_ofReal.comp (EuclideanSpace.proj i).continuous).aestronglyMeasurable.mul (Lp.memLp (b i)).1)
  filter_upwards with k
  simp only [level, Nat.cast_ofNat,show (2 : ℝ) / 2 = 1 by norm_num,Real.rpow_one,norm_smul,Real.norm_eq_abs,norm_mul,Complex.norm_real]
  have hw : 0 ≤ weight k := le_trans (norm_nonneg k) (norm_le_weight k)
  rw [abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le k i).trans (norm_le_weight k)) (norm_nonneg _)

/-- The distributional divergence test needs only the diagonal first derivatives in L². -/
theorem divergence_fourier_iff_of_coordinate_mem (a : Field d)
    (ha : ∀ i, MemLp (fun k : Space d => (k i : ℂ) * fourierField a i k) 2 volume) :
    divergence a = 0 ↔ Transverse (fourierField a) := by
  classical
  let c (i : Fin d) := (ha i).toLp _
  have hdiv : 𝓕 (divergence a) = (2 * π * Complex.I) • dist (∑ i, c i) := by
    change (fourierCLM ℂ (𝓢'(Space d, ℂ))) (∑ i : Fin d, ∂_{EuclideanSpace.single i (1 : ℝ)} (dist (a i))) = _
    rw [map_sum]
    simp only [fourierCLM_apply,TemperedDistribution.fourier_lineDerivOp_eq,dist,Lp.fourier_toTemperedDistribution_eq]
    rw [← Finset.smul_sum]
    congr 1
    change _ = (Lp.toTemperedDistributionCLM ℂ volume 2) (∑ i, c i)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hfi : (fun k : Space d => (inner ℝ k (EuclideanSpace.single i (1 : ℝ)) : ℂ)) = fun k : Space d => (k i : ℂ) := by ext k; simp [EuclideanSpace.inner_single_right]
    rw [hfi]
    apply weighted_regular _ _ (ha i)
    change (fun k : Space d => Complex.ofReal ((EuclideanSpace.proj i : Space d →L[ℝ] ℝ) k)).HasTemperateGrowth
    fun_prop
  have hinj : Function.Injective (Lp.toTemperedDistributionCLM ℂ (volume : Measure (Space d)) 2) :=
    LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot
  have hc : (∑ i, c i) = 0 ↔ Transverse (fourierField a) := by
    rw [Lp.eq_zero_iff_ae_eq_zero]
    have hsum := Lp.coeFn_finsetSum Finset.univ c
    have he := (ae_all_iff.mpr (fun i => (ha i).coeFn_toLp))
    apply eventually_congr
    filter_upwards [hsum,he] with k hk he
    change (↑↑(∑ i, c i) : Space d → ℂ) k = 0 ↔ _
    rw [hk,Finset.sum_apply]; simp only [c,he]
  refine Iff.trans ?_ hc
  rw [← (fourierEquiv ℂ (𝓢'(Space d, ℂ))).map_eq_zero_iff]
  change 𝓕 (divergence a) = 0 ↔ _
  have hπ : (2 * (π : ℂ) * Complex.I) ≠ 0 := by exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  rw [hdiv]
  have hz (v : 𝓢'(Space d, ℂ)) : (2 * (π : ℂ) * Complex.I) • v = 0 ↔ v = 0 := by
    constructor
    · intro h; ext1 φ
      have hh := congrArg (fun z : 𝓢'(Space d,ℂ) => z φ) h
      change (2 * (π : ℂ) * Complex.I) * v φ = 0 at hh
      exact (mul_eq_zero.mp hh).resolve_left hπ
    · rintro rfl; ext1 φ; exact mul_zero _
  rw [hz]
  exact (map_eq_zero_iff (Lp.toTemperedDistributionCLM ℂ (volume : Measure (Space d)) 2) hinj)


theorem divergence_fourier_iff (a : Field d) (ha : AllOrders (fourierField a)) :
    divergence a = 0 ↔ Transverse (fourierField a) :=
  divergence_fourier_iff_of_coordinate_mem a (coordinate_mem _ ha)


/-- Weighted Fourier coefficients with every integer Bessel norm finite. -/
@[ext] structure Spectrum (d : ℕ) where
  val : Field d
  orders : AllOrders val

/-- Physical L² fields in the domains of all integer Bessel potentials. -/
@[ext] structure Physical (d : ℕ) where
  val : Field d
  orders : AllOrders (fourierField val)

def weighted (b : Spectrum d) (m : ℕ) (i : Fin d) : Scalar d :=
  (b.orders m i).toLp _

def transform (a : Physical d) : Spectrum d := ⟨fourierField a.val,a.orders⟩

def inverse (b : Spectrum d) : Physical d := ⟨inverseField b.val,by intro m i; change MemLp (level _ (𝓕 (𝓕⁻ (b.val i)))) _ _; rw [fourier_fourierInv_eq]; exact b.orders m i⟩

@[simp] theorem transform_inverse (b : Spectrum d) : transform (inverse b) = b := by
  apply Spectrum.ext; funext i; exact fourier_fourierInv_eq (b.val i)

@[simp] theorem inverse_transform (a : Physical d) : inverse (transform a) = a := by
  apply Physical.ext; funext i; exact fourierInv_fourier_eq (a.val i)

def potentials (a : Physical d) (m : ℕ) (i : Fin d) : Scalar d := 𝓕⁻ (weighted (transform a) m i)

instance : TopologicalSpace (Spectrum d) := TopologicalSpace.induced weighted inferInstance
instance : TopologicalSpace (Physical d) := TopologicalSpace.induced potentials inferInstance

theorem transform_continuous : Continuous (transform (d:=d)) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi; intro m; apply continuous_pi; intro i
  have h := (continuous_apply i).comp ((continuous_apply m).comp (continuous_induced_dom : Continuous (potentials (d:=d))))
  exact (continuous_fourier.comp h).congr (fun a => fourier_fourierInv_eq _)

theorem inverse_continuous : Continuous (inverse (d:=d)) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi; intro m; apply continuous_pi; intro i
  have h := (continuous_apply i).comp ((continuous_apply m).comp (continuous_induced_dom : Continuous (weighted (d:=d))))
  exact (continuous_fourierInv.comp h).congr (by intro b; simp [potentials])

def Admissible (b : Spectrum d) := Hermitian b.val ∧ Transverse b.val
def Solenoidal (a : Physical d) := RealField a.val ∧ divergence a.val = 0

theorem admissible_iff (a : Physical d) : Solenoidal a ↔ Admissible (transform a) :=
  and_congr (real_fourier_iff _) (divergence_fourier_iff _ a.orders)

def physicalEnergy (m : ℕ) (a : Physical d) := ∑ i, ‖potentials a m i‖ ^ 2
def coeffEnergy (b : Spectrum d) (k : Space d) := ∑ i, ‖b.val i k‖ ^ 2

theorem level_norm (m : ℕ) (b : Scalar d) (k : Space d) :
    ‖level (m : ℝ) b k‖ ^ 2 = weight k ^ m * ‖b k‖ ^ 2 := by
  have hw : 0 ≤ weight k := (norm_nonneg k).trans (norm_le_weight k)
  simp only [level,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hw _),mul_pow]
  rw [← Real.rpow_mul_natCast hw]
  simp

theorem energy_identity (m : ℕ) (a : Physical d) :
    physicalEnergy m a = ∫ k, weight k ^ m * coeffEnergy (transform a) k := by
  let b := transform a
  have he (i : Fin d) := (b.orders m i).coeFn_toLp
  have hi (i : Fin d) : Integrable (fun k : Space d => weight k ^ m * ‖b.val i k‖ ^ 2) := by
    have H := (memLp_two_iff_integrable_sq_norm (b.orders m i).1).mp (b.orders m i)
    simpa only [level_norm] using H
  simp only [physicalEnergy,coeffEnergy,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i hi'
  change ‖𝓕⁻ (weighted b m i)‖ ^ 2 = _
  rw [show ‖𝓕⁻ (weighted b m i)‖ = ‖weighted b m i‖ from (Lp.fourierTransformₗᵢ (Space d) ℂ).symm.norm_map _]
  rw [← real_inner_self_eq_norm_sq (x:=weighted b m i),L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he i] with k hk
  change inner ℝ ((weighted b m i) k) ((weighted b m i) k) = _
  rw [real_inner_self_eq_norm_sq,show (weighted b m i) k = level (↑m) (b.val i) k from hk]
  exact level_norm m (b.val i) k


/-- Arbitrary polynomial L¹ moments of an all-order continuum spectrum. -/
theorem moment_integrable (b : Spectrum d) (i : Fin d) (r : ℕ) :
    Integrable (fun k : Space d => ‖k‖ ^ r * ‖b.val i k‖) := by
  let q := d + 2
  let n := r + q
  let invw := fun k : Space d => (1 + ‖k‖ ^ 2) ^ (-(q : ℝ) / 2)
  have hi : MemLp invw 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm (by apply Measurable.aestronglyMeasurable; dsimp [invw]; fun_prop)).mpr
    have hg : (Module.finrank ℝ (Space d) : ℝ) < 2 * q := by simp [q,Space]; linarith
    apply (integrable_rpow_neg_one_add_norm_sq hg (μ:=volume)).congr
    filter_upwards with k
    have hp : 0 ≤ 1 + ‖k‖ ^ 2 := by positivity
    simp only [invw,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hp _)]
    rw [← Real.rpow_mul_natCast hp]
    congr 1; push_cast; ring
  have hf := (b.orders (2 * n) i).norm
  have hb : Integrable (fun k => invw k * ‖level (↑(2 * n)) (b.val i) k‖) := hi.integrable_mul hf
  apply hb.mono' ((continuous_norm.pow r).aestronglyMeasurable.mul (Lp.memLp (b.val i)).1.norm)
  filter_upwards with k
  have hw : 1 ≤ weight k := by unfold weight; linarith [mul_nonneg (by positivity : 0 ≤ 4 * π ^ 2) (sq_nonneg ‖k‖)]
  have hw' : 1 + ‖k‖ ^ 2 ≤ weight k := by
    unfold weight
    exact add_le_add (le_refl 1) (le_mul_of_one_le_left (sq_nonneg ‖k‖) FourierScale.one_le_four_pi_sq)
  have he : (↑(2 * n) : ℝ) / 2 = (n : ℝ) := by push_cast; ring
  change ‖‖k‖ ^ r * ‖b.val i k‖‖ ≤ invw k * ‖level (↑(2 * n)) (b.val i) k‖
  simp only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg k) _) (norm_nonneg _)),
    level,he,Real.rpow_natCast,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ weight k) _)]
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hbase : 1 ≤ (1 + ‖k‖ ^ 2 : ℝ) := by nlinarith [sq_nonneg ‖k‖]
  have hfrac : (1 + ‖k‖ ^ 2) ^ ((q : ℝ) / 2) ≤ weight k ^ q := by
    calc
      _ ≤ (1 + ‖k‖ ^ 2) ^ (q : ℝ) := Real.rpow_le_rpow_of_exponent_le hbase (by have := (Nat.cast_nonneg q : (0:ℝ) ≤ q); linarith)
      _ ≤ weight k ^ q := by rw [Real.rpow_natCast]; exact pow_le_pow_left₀ (by linarith) hw' _
  change ‖k‖ ^ r ≤ (1 + ‖k‖ ^ 2) ^ (-(q : ℝ) / 2) * weight k ^ n
  rw [neg_div,Real.rpow_neg (by positivity),← div_eq_inv_mul]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)).mpr
  rw [show n = r + q from rfl,pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg k) (norm_le_weight k) _) hfrac (by positivity) (by positivity)

theorem inverse_smooth (b : Spectrum d) (i : Fin d) :
    ContDiff ℝ ∞ (𝓕⁻ (b.val i : Space d → ℂ)) := by
  have h : ContDiff ℝ ∞ (𝓕 (b.val i : Space d → ℂ)) := Real.contDiff_fourier (fun n _ => moment_integrable b i n)
  rw [show 𝓕⁻ (b.val i : Space d → ℂ) = (𝓕 (b.val i : Space d → ℂ)) ∘ Neg.neg from funext (Real.fourierInv_eq_fourier_neg _)]
  exact h.comp contDiff_neg



/-- Adjointness of inverse Fourier integration for integrable data tested against a Schwartz function. -/
theorem inverse_pairing {v : Space d → ℂ} (hv : Integrable v) (φ : 𝓢(Space d,ℂ)) :
    (∫ x, (𝓕⁻ φ) x • v x) = ∫ x, φ x • (𝓕⁻ v) x := by
  have ht : (-(innerₗ (Space d))).flip = -(innerₗ (Space d)) := by
    ext x y; change -inner ℝ y x = -inner ℝ x y; rw [real_inner_comm]
  have hL : Continuous (fun p : Space d × Space d => (-(innerₗ (Space d))) p.1 p.2) := continuous_inner.neg
  have hh := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -(innerₗ (Space d))) (μ := (volume : Measure (Space d))) (ν := (volume : Measure (Space d))) Real.continuous_fourierChar hL φ.integrable hv
  rw [ht] at hh
  simpa only [SchwartzMap.fourierInv_coe] using! hh

set_option maxHeartbeats 600000 in
theorem inverse_distribution_pairing (v : Scalar d) (hv : Integrable (v : Space d → ℂ)) (φ : 𝓢(Space d, ℂ)) :
    (∫ x, φ x • (𝓕⁻ v : Scalar d) x) = ∫ x, φ x • (𝓕⁻ (v : Space d → ℂ)) x := calc
    _ = dist (𝓕⁻ v) φ := (Lp.toTemperedDistribution_apply (𝓕⁻ v : Scalar d) φ).symm
    _ = (𝓕⁻ (dist v)) φ := congrArg (fun z : 𝓢'(Space d,ℂ) => z φ) (Lp.fourierInv_toTemperedDistribution_eq v).symm
    _ = ∫ x, (𝓕⁻ φ) x • v x := Lp.toTemperedDistribution_apply v (𝓕⁻ φ)
    _ = _ := inverse_pairing hv φ

/-- The absolutely convergent inverse integral represents the same physical L² class. -/
theorem inverse_integral_ae (b : Spectrum d) (i : Fin d) :
    (inverseField b.val i : Space d → ℂ) =ᵐ[volume] 𝓕⁻ (b.val i : Space d → ℂ) := by
  let v : Scalar d := b.val i
  have hv : Integrable (v : Space d → ℂ) := by
    apply (integrable_norm_iff (Lp.memLp v).1).mp
    simpa [v] using moment_integrable b i 0
  have f1 : LocallyIntegrable ((𝓕⁻ v : Scalar d) : Space d → ℂ) volume :=
    (Lp.memLp (𝓕⁻ v : Scalar d)).locallyIntegrable (by norm_num)
  have f2 : LocallyIntegrable (𝓕⁻ (v : Space d → ℂ)) volume := (inverse_smooth b i).continuous.locallyIntegrable
  refine ae_eq_of_integral_contDiff_smul_eq f1 f2 ?_
  intro g hg hs
  have hsc : HasCompactSupport (Complex.ofRealCLM ∘ g) := hs.comp_left rfl
  have hgd : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := Complex.ofRealCLM.contDiff.comp hg
  let φ := hsc.toSchwartzMap hgd
  have he := inverse_distribution_pairing v hv φ
  change (∫ x, (g x : ℂ) * _) = ∫ x, (g x : ℂ) * _ at he
  simpa only [Complex.real_smul,smul_eq_mul] using he
/-- Dilation from cycles to angular frequency includes its Lebesgue Jacobian. -/
theorem angular_integral (g : Space d → ℝ) :
    ((2 * π) ^ d)⁻¹ * (∫ q, g ((2 * π)⁻¹ • q)) = ∫ k, g k := by
  rw [Measure.integral_comp_inv_smul volume g (2 * π),show Module.finrank ℝ (Space d) = d by simp [Space]]
  rw [abs_of_pos (pow_pos (by positivity) _),smul_eq_mul,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

def SchwartzSpectrum (b : Field d) : Prop := ∀ i, ∃ φ : 𝓢(Space d, ℂ), φ.toLp 2 volume = b i

theorem fourier_schwartz_iff (a : Field d) : SchwartzSpectrum a ↔ SchwartzSpectrum (fourierField a) := by
  constructor
  · intro h i; obtain ⟨φ,hφ⟩ := h i
    exact ⟨𝓕 φ,by simp [fourierField,← hφ]⟩
  · intro h i; obtain ⟨φ,hφ⟩ := h i
    use 𝓕⁻ φ
    rw [← SchwartzMap.toLp_fourierInv_eq,hφ]
    exact fourierInv_fourier_eq _

end
end AttackOnStokes.Bridges.EuclideanSobolev
