import Spine.Bridges.QFAAdmissionPlanarStream
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Distribution.TemperateGrowth

/-! # O1/M2: native weak momentum as a continuous Schwartz residual

The coefficients below are the original velocity and weak gradient of
the dimensional physical witness, not a new selected solution.
Use an integrable inverse polynomial time weight for the kinetic and
quadratic convection terms, and the finite total dissipation for the
viscous term. Ordinary Lp Holder pairings then control the full
spacetime Schwartz topology. No positive-time smoothness is used.

These are proof-source candidates pending the assigned native build.
The frequency-localized duality/Bernstein step is a separate obligation.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace AttackOnStokes.Bridges.QFAAdmissionPlanarResidual

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace SchwartzMap LineDeriv
open D3_QFB.EnergyPath WeakQFDimensional QFAAdmissionPlanarStream

noncomputable section

abbrev timeMeasure : Measure ℝ := volume.restrict (Ici (0:ℝ))
abbrev jointMeasure : Measure Z := timeMeasure.prod volume

/-- Only the integrability of the inverse weight is used. Its polynomial
degree is selected from the standard temperate-growth theorem on R. -/
def timePower : ℕ := (volume : Measure ℝ).integrablePower
def weight (t : ℝ) : ℝ := (1+t)^timePower
def decay (t : ℝ) : ℝ := (weight t)⁻¹

private theorem weight_ge_one {t : ℝ} (ht : 0 ≤ t) : 1 ≤ weight t := by
  unfold weight
  exact one_le_pow₀ (by linarith : 1 ≤ 1+t)

private theorem weight_pos {t : ℝ} (ht : 0 ≤ t) : 0 < weight t :=
  zero_lt_one.trans_le (weight_ge_one ht)

private theorem decay_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ decay t :=
  inv_nonneg.mpr (weight_pos ht).le

private theorem decay_le_one {t : ℝ} (ht : 0 ≤ t) : decay t ≤ 1 := by
  rw [decay, ← one_div]
  exact (div_le_iff₀ (weight_pos ht)).mpr (by simpa using weight_ge_one ht)

private theorem measurable_decay : Measurable decay := by
  unfold decay weight
  fun_prop

theorem decay_integrable : Integrable decay timeMeasure := by
  have h := (Measure.integrable_pow_neg_integrablePower (volume : Measure ℝ)).integrableOn
    (s := Ici (0:ℝ))
  apply h.congr
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  have hp : 0 ≤ 1+t := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg ht, Real.rpow_neg hp, Real.rpow_natCast]
  rfl

private theorem ae_nonnegative_time : ∀ᵐ z ∂jointMeasure, 0 ≤ z.1 := by
  apply (ae_prod_iff_ae_ae (p := fun z : Z => 0 ≤ z.1)
    (measurableSet_le measurable_const measurable_fst)).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  exact .of_forall fun _ => ht

variable {ν : ℝ} {a : Field (euclidean 2)}

/-- This energy bound uses the actual representative relation at every
nonnegative time, not an arbitrary jointly measurable surrogate. -/
theorem raw_kinetic (hν : 0 < ν) (p : LHPath (euclidean 2) ν a)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x : Plane => ‖p.2.raw t x‖^2) volume ∧
      (∫ x : Plane, ‖p.2.raw t x‖^2) ≤ ‖a‖^2 := by
  have hu := Lp.memLp (p.1 t)
  have hi := (memLp_two_iff_integrable_sq_norm hu.1).mp hu
  have eq : (fun x : Plane => ‖p.1 t x‖^2) =ᵐ[volume]
      (fun x : Plane => ‖p.2.raw t x‖^2) :=
    (p.2.represents t ht).mono (fun _ hx => congrArg (fun y : Plane => ‖y‖^2) hx)
  refine ⟨hi.congr eq, ?_⟩
  have normEq : (∫ x : Plane, ‖p.1 t x‖^2) = ‖p.1 t‖^2 := by
    simpa only [real_inner_self_eq_norm_sq] using
      (L2.inner_def (𝕜:=ℝ) (p.1 t) (p.1 t)).symm
  rw [← integral_congr_ae eq, normEq]
  have hn : 0 ≤ ∫ s in Icc (0:ℝ) t, dissip (euclidean 2) p.2.grad s :=
    integral_nonneg (fun _ => integral_nonneg (fun _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _))
  linarith only [p.2.energy t ht, mul_nonneg (show 0 ≤ 2*ν by positivity) hn]

/-- Joint spacetime integrability of the actual weighted kinetic density. -/
theorem weighted_kinetic_integrable (hν : 0 < ν) (p : LHPath (euclidean 2) ν a) :
    Integrable (fun z : Z => decay z.1 * ‖p.2.raw z.1 z.2‖^2) jointMeasure := by
  let f : Z → ℝ := fun z => decay z.1 * ‖p.2.raw z.1 z.2‖^2
  have hd : AEStronglyMeasurable (fun z : Z => decay z.1) jointMeasure :=
    (measurable_decay.comp measurable_fst).aestronglyMeasurable
  have hu : AEStronglyMeasurable (fun z : Z => p.2.raw z.1 z.2) jointMeasure :=
    p.2.measurableRaw
  refine ⟨hd.mul (hu.norm.pow 2), ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  change (∫⁻ z : Z, ENNReal.ofReal ‖f z‖ ∂jointMeasure) < ⊤
  apply (lintegral_prod_le _).trans_lt
  have cap :
      (∫⁻ t ∂timeMeasure, ∫⁻ x : Plane, ENNReal.ofReal ‖f (t,x)‖) ≤
        ∫⁻ t ∂timeMeasure, ENNReal.ofReal (decay t * ‖a‖^2) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    obtain ⟨hi, hE⟩ := raw_kinetic hν p ht
    have hn (x : Plane) : 0 ≤ decay t * ‖p.2.raw t x‖^2 :=
      mul_nonneg (decay_nonneg ht) (sq_nonneg _)
    calc
      _ = ∫⁻ x : Plane, ENNReal.ofReal (decay t * ‖p.2.raw t x‖^2) := by
        apply lintegral_congr
        intro x
        rw [show f (t,x) = decay t * ‖p.2.raw t x‖^2 from rfl,
          Real.norm_of_nonneg (hn x)]
      _ = ENNReal.ofReal (decay t * (∫ x : Plane, ‖p.2.raw t x‖^2)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
          (.of_forall hn), integral_const_mul]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hE (decay_nonneg ht))
  refine cap.trans_lt ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (decay_integrable.mul_const (‖a‖^2))
    (by filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
        exact mul_nonneg (decay_nonneg ht) (sq_nonneg _))]
  exact ENNReal.ofReal_lt_top

def weightedVelocity (p : LHPath (euclidean 2) ν a) (z : Z) : Plane :=
  decay z.1 • p.2.raw z.1 z.2

def weightedConvection (p : LHPath (euclidean 2) ν a) (i : Fin 2) (z : Z) : Plane :=
  (decay z.1 * p.2.raw z.1 z.2 i) • p.2.raw z.1 z.2

/-- Weighted velocity lies in actual joint L2. -/
theorem weightedVelocity_mem (hν : 0 < ν) (p : LHPath (euclidean 2) ν a) :
    MemLp (weightedVelocity p) 2 jointMeasure := by
  have hd := (measurable_decay.comp (measurable_fst : Measurable (Prod.fst : Z → ℝ))).aestronglyMeasurable
  have hu : AEStronglyMeasurable (weightedVelocity p) jointMeasure :=
    hd.smul p.2.measurableRaw
  apply (memLp_two_iff_integrable_sq_norm hu).mpr
  apply (weighted_kinetic_integrable hν p).mono' (hu.norm.pow 2)
  filter_upwards [ae_nonnegative_time] with z hz
  rw [Real.norm_of_nonneg (sq_nonneg _), weightedVelocity, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (decay_nonneg hz), mul_pow]
  exact mul_le_mul_of_nonneg_right
    (by nlinarith only [mul_nonneg (decay_nonneg hz) (sub_nonneg.mpr (decay_le_one hz))])
    (sq_nonneg _)

/-- Each weighted nonlinear convection coefficient lies in actual joint L1. -/
theorem weightedConvection_mem (hν : 0 < ν) (p : LHPath (euclidean 2) ν a) (i : Fin 2) :
    MemLp (weightedConvection p i) 1 jointMeasure := by
  have hu : AEStronglyMeasurable (fun z : Z => p.2.raw z.1 z.2) jointMeasure :=
    p.2.measurableRaw
  have hi : AEStronglyMeasurable (fun z : Z => p.2.raw z.1 z.2 i) jointMeasure :=
    (EuclideanSpace.proj (𝕜:=ℝ) i).continuous.comp_aestronglyMeasurable hu
  have hd := (measurable_decay.comp (measurable_fst : Measurable (Prod.fst : Z → ℝ))).aestronglyMeasurable
  apply memLp_one_iff_integrable.mpr
  apply (weighted_kinetic_integrable hν p).mono' ((hd.mul hi).smul hu)
  filter_upwards [ae_nonnegative_time] with z hz
  rw [weightedConvection, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (decay_nonneg hz), pow_two, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (decay_nonneg hz)
  exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (p.2.raw z.1 z.2) i) (norm_nonneg _)

/-- Extend the finite-slab native dissipation budget to the full half-line
by monotone exhaustion, preserving infinity in the extended integral. -/
theorem total_dissipation (hν : 0 < ν) (p : LHPath (euclidean 2) ν a) :
    (∫⁻ t ∂timeMeasure, ENNReal.ofReal (dissip (euclidean 2) p.2.grad t)) ≤
      ENNReal.ofReal (‖a‖^2/(2*ν)) := by
  let f := fun t => ENNReal.ofReal (dissip (euclidean 2) p.2.grad t)
  let μ : Measure ℝ := volume.withDensity f
  let I (n : ℕ) := Icc (0:ℝ) (n:ℝ)
  have hn (t : ℝ) : 0 ≤ dissip (euclidean 2) p.2.grad t :=
    integral_nonneg (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have cover : (⋃ n, I n) = Ici (0:ℝ) := by
    ext t
    simp only [mem_iUnion, mem_Ici]
    constructor
    · rintro ⟨n,ht⟩
      exact ht.1
    · intro ht
      obtain ⟨n,hn⟩ := exists_nat_gt t
      exact ⟨n, ht, hn.le⟩
  have mono : Monotone I := fun i j h => Icc_subset_Icc_right (by exact_mod_cast h)
  calc
    _ = μ (Ici (0:ℝ)) := (withDensity_apply f measurableSet_Ici).symm
    _ = ⨆ n, μ (I n) := by rw [← cover, mono.measure_iUnion]
    _ ≤ _ := by
      apply iSup_le
      intro n
      rw [show μ (I n) = ∫⁻ t in I n, f t from withDensity_apply f measurableSet_Icc]
      change (∫⁻ t in I n, ENNReal.ofReal (dissip (euclidean 2) p.2.grad t)) ≤ _
      rw [← ofReal_integral_eq_lintegral_ofReal
        (p.2.finiteDissipation n (by positivity)) (.of_forall hn)]
      apply ENNReal.ofReal_le_ofReal
      apply (le_div_iff₀ (by positivity : 0 < 2*ν)).mpr
      linarith only [p.2.energy n (by positivity), sq_nonneg ‖p.1 n‖]

/-- Each component of the original weak gradient is in full joint L2. -/
theorem gradient_mem (hν : 0 < ν) (p : LHPath (euclidean 2) ν a) (i : Fin 2) :
    MemLp (fun z : Z => p.2.grad z.1 i z.2) 2 jointMeasure := by
  have hm := p.2.measurableGrad i
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  refine ⟨hm.norm.pow 2, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  apply (lintegral_prod_le _).trans_lt
  refine (lintegral_mono_ae ?_).trans_lt
    ((total_dissipation hν p).trans_lt ENNReal.ofReal_lt_top)
  filter_upwards [p.2.gradient] with t ht
  have hi (j : Fin 2) := (memLp_two_iff_integrable_sq_norm (ht.1 j).1).mp (ht.1 j)
  calc
    _ = ∫⁻ x : Plane, ENNReal.ofReal (‖p.2.grad t i x‖^2) := by
      apply lintegral_congr
      intro x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
    _ = ENNReal.ofReal (∫ x : Plane, ‖p.2.grad t i x‖^2) :=
      (ofReal_integral_eq_lintegral_ofReal (hi i) (.of_forall fun _ => sq_nonneg _)).symm
    _ ≤ ENNReal.ofReal (dissip (euclidean 2) p.2.grad t) := by
      apply ENNReal.ofReal_le_ofReal
      unfold dissip
      apply integral_mono_ae (hi i) (integrable_finsetSum Finset.univ (fun j _ => hi j))
      exact .of_forall fun x => Finset.single_le_sum (fun j _ => sq_nonneg ‖p.2.grad t j x‖)
        (Finset.mem_univ i)

/-! All preceding membership statements concern the actual coefficients.
The following continuous-linear construction does not introduce any
additional regularity assumptions. -/

local instance : jointMeasure.HasTemperateGrowth := by
  obtain ⟨n, hn⟩ := (inferInstance : (volume : Measure Z).HasTemperateGrowth).exists_integrable
  refine ⟨⟨n, hn.mono_measure ?_⟩⟩
  change timeMeasure.prod volume ≤ (volume : Measure ℝ).prod (volume : Measure Plane)
  exact Measure.prod_mono Measure.restrict_le_self le_rfl

/-- Polynomial multiplication and differentiation preserve Schwartz tests. -/
def weightCLM : Vector →L[ℝ] Vector :=
  SchwartzMap.smulLeftCLM Plane
    (g := fun z : Z => weight z.1) (by unfold weight; fun_prop)

def dirCLM (v : Z) : Vector →L[ℝ] Vector := lineDerivOpCLM ℝ Vector v

def timeDir : Z := (1,0)

private theorem timeDir_apply (v : Vector) (t : ℝ) (x : Plane) :
    dirCLM timeDir v (t,x) = deriv (fun s => v (s,x)) t := by
  change fderiv ℝ (v : Z → Plane) (t,x) timeDir = _
  have hline : HasDerivAt (fun s : ℝ => (s,x)) timeDir t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
  exact (((v.smooth ⊤).differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt
    hline).deriv.symm

private theorem spaceDir_apply (v : Vector) (i : Fin 2) (t : ℝ) (x : Plane) :
    dirCLM (spatial i) v (t,x) = dx (euclidean 2) (fun y => v (t,y)) i x := by
  let q : Plane := e i
  have hl : HasDerivAt (fun s : ℝ => x+s • q) q 0 := by
    have hc : HasDerivAt (fun _ : ℝ => x) 0 0 := hasDerivAt_const _ _
    simpa only [Pi.add_apply, zero_add, one_smul] using
      hc.add ((hasDerivAt_id' (0:ℝ)).smul_const q)
  have hline : HasDerivAt (fun s : ℝ => (t,x+s • q)) (spatial i) 0 :=
    (hasDerivAt_const (0:ℝ) t).prodMk hl
  have h := ((v.smooth ⊤).differentiable (by simp) (t,x+(0:ℝ) • q)).hasFDerivAt.comp_hasDerivAt hline
  change fderiv ℝ (v : Z → Plane) (t,x) (spatial i) =
    deriv (fun s => v (t,x+s • q)) 0
  simpa only [zero_smul, add_zero, Function.comp_apply] using h.deriv.symm

/-- Fixed physical Lp coefficient paired with the genuine Schwartz
Lp embedding. This supplies both continuity and actual integrability. -/
def pairingCLM (r s : ℝ≥0∞) [ENNReal.HolderConjugate r s]
    [Fact (1 ≤ r)] [Fact (1 ≤ s)] (f : Z → Plane) (hf : MemLp f r jointMeasure) :
    Vector →L[ℝ] ℝ :=
  ((innerSL ℝ).lpPairing jointMeasure r s (hf.toLp f)).comp
    (SchwartzMap.toLpCLM ℝ Plane s jointMeasure)

theorem pairingCLM_eval (r s : ℝ≥0∞) [ENNReal.HolderConjugate r s]
    [Fact (1 ≤ r)] [Fact (1 ≤ s)] (f : Z → Plane) (hf : MemLp f r jointMeasure)
    (v : Vector) :
    pairingCLM r s f hf v = ∫ z : Z, ⟪f z, v z⟫_ℝ ∂jointMeasure := by
  change (innerSL ℝ).lpPairing jointMeasure r s (hf.toLp f)
    (v.toLp s jointMeasure) = _
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, v.coeFn_toLp s jointMeasure] with z hz hv
  rw [hz,hv]
  rfl

theorem pairing_integrable (r s : ℝ≥0∞) [ENNReal.HolderConjugate r s]
    (f : Z → Plane) (hf : MemLp f r jointMeasure) (v : Vector) :
    Integrable (fun z : Z => ⟪f z,v z⟫_ℝ) jointMeasure :=
  memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hf (v.memLp s jointMeasure))

private theorem weight_cancel {t : ℝ} (ht : 0 ≤ t) (b c : Plane) (r : ℝ) :
    ⟪(decay t*r) • b, weight t • c⟫_ℝ = r*⟪b,c⟫_ℝ := by
  rw [real_inner_smul_left, real_inner_smul_right]
  have h : decay t * weight t = 1 := inv_mul_cancel₀ (weight_pos ht).ne'
  calc
    _ = (decay t * weight t) * (r*⟪b,c⟫_ℝ) := by ring
    _ = _ := by rw [h,one_mul]

/-- Restriction to time zero is a genuine Schwartz continuous linear map. -/
def initialSlice : Vector →L[ℝ] 𝓢(Plane,Plane) :=
  SchwartzMap.compCLM ℝ (g := fun x : Plane => ((0:ℝ),x)) (by fun_prop)
    ⟨1,1,fun x => by
      simp only [pow_one,one_mul]
      exact (Prod.norm_snd_le ((0:ℝ),x)).trans (by linarith)⟩

def initialCLM (a : Field (euclidean 2)) : Vector →L[ℝ] ℝ :=
  ((innerSL ℝ).lpPairing volume 2 2 a).comp
    ((SchwartzMap.toLpCLM ℝ Plane 2 volume).comp initialSlice)

theorem initialCLM_eval (a : Field (euclidean 2)) (v : Vector) :
    initialCLM a v = ∫ x : Plane, ⟪a x,v (0,x)⟫_ℝ := by
  change (innerSL ℝ).lpPairing volume 2 2 a ((initialSlice v).toLp 2 volume) = _
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [(initialSlice v).coeFn_toLp 2 volume] with x hx
  rw [hx]
  rfl

/-- Exact continuous-linear realization of the native residual, on the
original energy witness. -/
def momentumCLM (hν : 0 < ν) (p : LHPath (euclidean 2) ν a) : Vector →L[ℝ] ℝ :=
  (pairingCLM 2 2 (weightedVelocity p) (weightedVelocity_mem hν p)).comp
    (weightCLM.comp (dirCLM timeDir)) +
  (∑ i : Fin 2, (pairingCLM 1 ⊤ (weightedConvection p i)
      (weightedConvection_mem hν p i)).comp (weightCLM.comp (dirCLM (spatial i)))) -
  ν • (∑ i : Fin 2, (pairingCLM 2 2 (fun z => p.2.grad z.1 i z.2)
      (gradient_mem hν p i)).comp (dirCLM (spatial i))) + initialCLM a

/-- Fubini, the actual representative equalities, and pointwise weight
cancellation identify the continuous functional with the literal
iterated weak-momentum integral. -/
theorem momentumCLM_eq_native (hν : 0 < ν) (p : LHPath (euclidean 2) ν a)
    (v : Vector) : momentumCLM hν p v = nativeResidual p v := by
  let T (z : Z) := ⟪weightedVelocity p z,weightCLM (dirCLM timeDir v) z⟫_ℝ
  let C (i : Fin 2) (z : Z) :=
    ⟪weightedConvection p i z,weightCLM (dirCLM (spatial i) v) z⟫_ℝ
  let G (i : Fin 2) (z : Z) := ⟪p.2.grad z.1 i z.2,dirCLM (spatial i) v z⟫_ℝ
  let F (z : Z) := T z + (∑ i, C i z) - ν*(∑ i, G i z)
  have hT : Integrable T jointMeasure :=
    pairing_integrable 2 2 _ (weightedVelocity_mem hν p) _
  have hC (i : Fin 2) : Integrable (C i) jointMeasure :=
    pairing_integrable 1 ⊤ _ (weightedConvection_mem hν p i) _
  have hG (i : Fin 2) : Integrable (G i) jointMeasure :=
    pairing_integrable 2 2 _ (gradient_mem hν p i) _
  have hc := integrable_finsetSum Finset.univ (fun i _ => hC i)
  have hg := integrable_finsetSum Finset.univ (fun i _ => hG i)
  have hF : Integrable F jointMeasure := (hT.add hc).sub (hg.const_mul ν)
  have ev (w : Vector) (z : Z) : weightCLM w z = weight z.1 • w z :=
    SchwartzMap.smulLeftCLM_apply_apply (by unfold weight; fun_prop) w z
  have eqT (z : Z) (hz : 0 ≤ z.1) :
      T z = ⟪p.2.raw z.1 z.2,deriv (fun s => v (s,z.2)) z.1⟫_ℝ := by
    dsimp [T]
    rw [ev, timeDir_apply, weightedVelocity]
    simpa only [mul_one,one_mul] using
      (weight_cancel hz (p.2.raw z.1 z.2) (deriv (fun s => v (s,z.2)) z.1) 1)
  have eqC (i : Fin 2) (z : Z) (hz : 0 ≤ z.1) :
      C i z = p.2.raw z.1 z.2 i *
        ⟪p.2.raw z.1 z.2,dx (euclidean 2) (fun y => v (z.1,y)) i z.2⟫_ℝ := by
    dsimp [C]
    rw [ev,spaceDir_apply,weightedConvection]
    exact weight_cancel hz _ _ _
  have eqG (i : Fin 2) (z : Z) :
      G i z = ⟪p.2.grad z.1 i z.2,dx (euclidean 2) (fun y => v (z.1,y)) i z.2⟫_ℝ := by
    dsimp [G]
    rw [spaceDir_apply]
  have sumEq :
      (∫ z, F z ∂jointMeasure) =
        (∫ z, T z ∂jointMeasure) + (∑ i : Fin 2, ∫ z, C i z ∂jointMeasure) -
          ν*(∑ i : Fin 2, ∫ z, G i z ∂jointMeasure) := by
    dsimp [F]
    rw [integral_sub (hT.add hc) (hg.const_mul ν), integral_add hT hc, integral_const_mul,
      integral_finsetSum Finset.univ (fun i _ => hC i),
      integral_finsetSum Finset.univ (fun i _ => hG i)]
  have first : momentumCLM hν p v =
      (∫ z, F z ∂jointMeasure) + (∫ x : Plane, ⟪a x,v (0,x)⟫_ℝ) := by
    unfold momentumCLM
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sum_apply, smul_eq_mul, pairingCLM_eval, initialCLM_eval]
    rw [sumEq]
    rfl
  rw [first, integral_prod _ hF]
  unfold nativeResidual
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  apply integral_congr_ae
  filter_upwards with x
  dsimp [F]
  rw [eqT (t,x) ht]
  simp only [eqC _ (t,x) ht, eqG, Prod.fst, Prod.snd]

/-- The outstanding continuity premise of the preceding stream module is
discharged in this source candidate. -/
theorem nativeResidual_continuous (hν : 0 < ν) (p : LHPath (euclidean 2) ν a) :
    Continuous (nativeResidual p) :=
  (momentumCLM hν p).continuous.congr (momentumCLM_eq_native hν p)

theorem nativeResidual_stream (hν : 0 < ν) (p : LHPath (euclidean 2) ν a)
    (ψ : Scalar) : nativeResidual p (stream ψ) = 0 :=
  nativeResidual_stream_of_continuous p (nativeResidual_continuous hν p) ψ

#check @weighted_kinetic_integrable
#check @weightedVelocity_mem
#check @weightedConvection_mem
#check @total_dissipation
#check @gradient_mem
#check @nativeResidual_continuous
#check @nativeResidual_stream

end
end AttackOnStokes.Bridges.QFAAdmissionPlanarResidual
