import MMSMPhysical.LocalNative.Deterministic.Spine.WholeCompact
import MMSMPhysical.LocalNative.Deterministic.Spine.WholeWork
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-!
D05. Take the four spatial classes only on the active interval. The
force is their indicated linear combination. No time differentiability
of a Hilbert-space path is used to form any of these classes.
-/

noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Set Filter FourierTransform
open scoped ENNReal ContDiff Topology InnerProductSpace FourierTransform
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 80000

namespace MMSMPhysical.LocalNative.Deterministic
variable {d : ℕ} {ν H : ℝ} {a : Euclidean.Datum d}
  {u : Euclidean.Velocity d} {p : Euclidean.Pressure d}
local notation "X" => Euclidean.Space d

def advect (v : Euclidean.Field d) : Euclidean.Field d :=
  fun x => fderiv ℝ v x (v x)

private theorem sums_mem (v : Fin d → Euclidean.Field d)
    (h : ∀ i, MemLp (v i) 2 volume) (s : Finset (Fin d)) :
    MemLp (fun x => ∑ i ∈ s, v i x) 2 volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (MemLp.zero : MemLp (fun _ : X => (0 : X)) 2 volume)
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (h i).add ih

theorem EnergyJets.lap_mem {v : Euclidean.Field d} (j : EnergyJets v) :
    MemLp (Euclidean.laplacian v) 2 volume :=
  sums_mem _ j.diagonal Finset.univ

theorem EnergyJets.advect_mem {v : Euclidean.Field d} (j : EnergyJets v)
    (hv : ContDiff ℝ ∞ v) : MemLp (advect v) 2 volume := by
  let w (i : Fin d) (x : X) := v x i • Euclidean.spatialDerivative v i x
  have hw (i : Fin d) : MemLp (w i) 2 volume := by
    have hm : MemLp (fun x => ‖v x‖ * ‖Euclidean.spatialDerivative v i x‖) 2 volume :=
      (j.first i).norm.mul' j.bounded.norm
    have hc : Continuous (w i) :=
      ((PiLp.continuous_apply 2 _ i).comp hv.continuous).smul
        ((hv.continuous_fderiv (by simp)).clm_apply continuous_const)
    apply hm.mono' hc.aestronglyMeasurable
    exact .of_forall fun x => by
      unfold w
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (v x) i) (norm_nonneg _)
  apply (sums_mem w hw Finset.univ).ae_eq
  exact .of_forall fun x => by
    have split : (∑ i : Fin d, v x i • Euclidean.basis i) = v x := by
      ext k
      change (PiLp.proj 2 (fun _ : Fin d => ℝ) k : X →L[ℝ] ℝ)
        (∑ i : Fin d, v x i • Euclidean.basis i) = v x k
      rw [map_sum]
      simp [Euclidean.basis, PiLp.smul_apply, EuclideanSpace.single_apply]
    have he := congrArg (fun y => fderiv ℝ v x y) split
    simp only [map_sum, map_smul] at he
    exact he

theorem smooth_velocity (hH : 0 < H)
    (sol : Euclidean.Evolution ν a u p (ENNReal.ofReal H))
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) H) : ContDiff ℝ ∞ (u t) :=
  sol.velocity_smooth.comp_contDiff
    (show ContDiff ℝ ∞ (fun x : X => (t,x)) from contDiff_const.prodMk contDiff_id)
    (fun _ => active_of_time hH ht)

theorem velocity_mem (hH : 0 < H)
    (sol : Euclidean.Evolution ν a u p (ENNReal.ofReal H))
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) H) : MemLp (u t) 2 volume := by
  obtain ⟨B,hB⟩ := sol.energy_bound
  have hc := (smooth_velocity hH sol ht).continuous
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  apply (lintegral_ofReal_ne_top_iff_integrable (hc.norm.pow 2).aestronglyMeasurable
    (.of_forall fun _ => sq_nonneg _)).mp
  exact ne_of_lt ((hB t (active_of_time hH ht)).trans_lt (ENNReal.coe_lt_top))

def classOn (H : ℝ) (v : Euclidean.Velocity d) (t : ℝ) : PhysicalL2 d := by
  classical
  exact if h : t ∈ Ico (0 : ℝ) H ∧ MemLp (v t) 2 volume then h.2.toLp (v t) else 0

theorem classOn_ae {v : Euclidean.Velocity d} {t : ℝ} (ht : t ∈ Ico (0 : ℝ) H)
    (hv : MemLp (v t) 2 volume) : classOn H v t =ᵐ[volume] v t := by
  unfold classOn
  rw [dif_pos (And.intro ht hv)]
  exact hv.coeFn_toLp

def diffusionClass (H : ℝ) (u : Euclidean.Velocity d) : ℝ → PhysicalL2 d :=
  classOn H (fun t => Euclidean.laplacian (u t))
def transportClass (H : ℝ) (u : Euclidean.Velocity d) : ℝ → PhysicalL2 d :=
  classOn H (fun t => advect (u t))
def gradientClass (H : ℝ) (u : Euclidean.Velocity d) : ℝ → PhysicalL2 d :=
  classOn H (fun t => Euclidean.gradient (recoveredPressure u t))
def forceClass (ν H : ℝ) (u : Euclidean.Velocity d) (t : ℝ) : PhysicalL2 d :=
  ν • diffusionClass H u t - transportClass H u t - gradientClass H u t

structure SliceBounds (u : Euclidean.Velocity d) (t : ℝ) : Prop where
  jets : EnergyJets (u t)
  weighted : ∀ n : ℕ, Integrable (fun k => ‖k‖ ^ n • pressureModes (u t) k)

theorem SliceBounds.integrable {t : ℝ} (b : SliceBounds u t) :
    Integrable (pressureModes (u t)) := by
  simpa only [pow_zero, one_smul] using b.weighted 0

theorem SliceBounds.moments {t : ℝ} (b : SliceBounds u t) (n : ℕ) :
    Integrable (fun k => ‖k‖ ^ n * ‖pressureModes (u t) k‖) := by
  apply (b.weighted n).norm.congr
  exact .of_forall fun k => by
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg k) n)]

/-- The pressure multiplier has absolute value at most one, including
the zero wave number under the field convention for division. -/
private theorem multiplier_le (k : X) (i j : Fin d) :
    ‖((k i : ℂ) * (k j : ℂ)) / ((‖k‖ ^ 2 : ℝ) : ℂ)‖ ≤ 1 := by
  rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hk : ‖k‖ = 0
  · simp [hk]
  rw [div_le_one (sq_pos_of_ne_zero hk), pow_two]
  exact mul_le_mul (PiLp.norm_apply_le k i) (PiLp.norm_apply_le k j)
    (norm_nonneg _) (norm_nonneg _)

theorem pressureModes_bounded (v : Euclidean.Field d) :
    ∃ C : ℝ, ∀ k, ‖pressureModes v k‖ ≤ C := by
  let f (i j : Fin d) (x : X) : ℂ := ((v x i * v x j : ℝ) : ℂ)
  have hf (i j : Fin d) (k : X) : ‖𝓕 (f i j) k‖ ≤ ∫ x, ‖f i j x‖ := by
    rw [Real.fourier_eq]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    simp_rw [Circle.norm_smul]
  refine ⟨∑ i : Fin d, ∑ j : Fin d, ∫ x, ‖f i j x‖, ?_⟩
  intro k
  rw [pressureModes, norm_neg]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (multiplier_le k i j)).trans (hf i j k)

theorem SliceBounds.square {t : ℝ} (b : SliceBounds u t) :
    MemLp (pressureModes (u t)) 2 volume := by
  obtain ⟨C, hC⟩ := pressureModes_bounded (u t)
  have hm := b.integrable.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  apply (b.integrable.norm.const_mul C).mono' (hm.norm.pow 2)
  exact .of_forall fun x => by
    rw [Real.norm_of_nonneg (sq_nonneg _), pow_two]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

/- The inverse multiplier calculation is adapted from the Euclidean
directional Fourier bounds. The two norms needed for first derivatives
come from the first and second absolute moments and the order-zero bound. -/
namespace PressureSpatial
open Real VectorFourier

def symbol (a : X) (f : X → ℂ) (k : X) : ℂ :=
  ((inner ℝ a ((2 * Real.pi) • k) : ℂ) * Complex.I) * f k

private theorem directional {f : X → ℂ} (hf : Integrable f)
    (hf₁ : Integrable (fun k => ‖k‖ * ‖f k‖)) (x a : X) :
    fderiv ℝ (𝓕⁻ f) x a = 𝓕⁻ (symbol a f) x := by
  let L := innerSL ℝ (E := X)
  let D := fourierSMulRight L f
  have hD : Integrable D := by
    refine (hf₁.const_mul (2 * Real.pi * ‖L‖)).mono' hf.aestronglyMeasurable.fourierSMulRight ?_
    filter_upwards with k
    simpa [D, mul_assoc] using norm_fourierSMulRight_le L f k
  have hd := (hasFDerivAt_fourier hf hf₁ (-x)).comp x (hasFDerivAt_id x).neg
  have he : (𝓕⁻ f) = 𝓕 f ∘ Neg.neg := funext (fourierInv_eq_fourier_neg f)
  rw [he]
  have hder := congrArg (fun M : X →L[ℝ] ℂ => M a) hd.fderiv
  change _ = (𝓕 D) (-x) (-a) at hder
  rw [hder, fourier_continuousLinearMap_apply hD, fourierInv_eq_fourier_neg]
  apply congrArg (fun g : X → ℂ => 𝓕 g (-x))
  funext k
  simp only [symbol, D, L, fourierSMulRight_apply, innerSL_apply_apply ℝ, inner_neg_right,
    inner_smul_right, real_inner_comm k a, smul_eq_mul, Complex.real_smul, Complex.ofReal_neg,
    Complex.ofReal_mul]
  push_cast
  ring

private theorem symbol_integrability {f : X → ℂ} (hf : Integrable f)
    (hf₁ : Integrable (fun k => ‖k‖ * ‖f k‖))
    (hf₂ : Integrable (fun k => ‖k‖ ^ 2 * ‖f k‖))
    {C : ℝ} (hb : ∀ k, ‖f k‖ ≤ C) (a : X) :
    Integrable (symbol a f) ∧ MemLp (symbol a f) 2 volume := by
  let B := ‖a‖ * ‖2 * Real.pi‖
  have hm : AEStronglyMeasurable (symbol a f) volume := by
    have hc : Continuous (fun k : X =>
        (inner ℝ a ((2 * Real.pi) • k) : ℂ) * Complex.I) := by fun_prop
    exact hc.aestronglyMeasurable.mul hf.aestronglyMeasurable
  have h (k : X) : ‖symbol a f k‖ ≤ B * (‖k‖ * ‖f k‖) := by
    unfold symbol
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
    have hi := norm_inner_le_norm (𝕜 := ℝ) a ((2 * Real.pi) • k)
    rw [norm_smul] at hi
    calc
      _ ≤ (‖a‖ * (‖2 * Real.pi‖ * ‖k‖)) * ‖f k‖ :=
        mul_le_mul_of_nonneg_right hi (norm_nonneg _)
      _ = _ := by unfold B; ring
  refine ⟨(hf₁.const_mul B).mono' hm (.of_forall h), ?_⟩
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  apply (hf₂.const_mul (B ^ 2 * C)).mono' (hm.norm.pow 2)
  exact .of_forall fun k => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ (B * (‖k‖ * ‖f k‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h k) _
      _ = (B ^ 2 * ‖f k‖) * (‖k‖ ^ 2 * ‖f k‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hb k) (sq_nonneg B)) (by positivity)

theorem inverse_smooth {f : X → ℂ}
    (hm : ∀ n : ℕ, Integrable (fun k => ‖k‖ ^ n * ‖f k‖)) :
    ContDiff ℝ ∞ (𝓕⁻ f) := by
  have h : ContDiff ℝ ∞ (𝓕 f) := Real.contDiff_fourier (fun n _ => hm n)
  rw [show 𝓕⁻ f = (𝓕 f) ∘ Neg.neg from funext (Real.fourierInv_eq_fourier_neg _)]
  exact h.comp contDiff_neg

theorem gradient_mem {f : X → ℂ} (hf : Integrable f)
    (hm : ∀ n : ℕ, Integrable (fun k => ‖k‖ ^ n * ‖f k‖))
    {C : ℝ} (hb : ∀ k, ‖f k‖ ≤ C) :
    MemLp (Euclidean.gradient (fun x => (𝓕⁻ f x).re)) 2 volume := by
  let q := fun x => (𝓕⁻ f x).re
  have h1 : Integrable (fun k => ‖k‖ * ‖f k‖) := by simpa only [pow_one] using hm 1
  have hi (a : X) : MemLp (fun x => fderiv ℝ q x a) 2 volume := by
    obtain ⟨hs, hs₂⟩ := symbol_integrability hf h1 (hm 2) hb a
    have hv := Complex.reCLM.comp_memLp' (inverse_mem_two _ hs hs₂)
    apply hv.ae_eq
    exact .of_forall fun x => by
      have hd := Complex.reCLM.hasFDerivAt.comp x
        (((inverse_smooth hm).differentiable (by simp) x).hasFDerivAt)
      have hd' := congrArg (fun A : X →L[ℝ] ℝ => A a) hd.fderiv
      change fderiv ℝ q x a = (fderiv ℝ (𝓕⁻ f) x a).re at hd'
      rw [directional hf h1 x a] at hd'
      exact hd'.symm
  let v (i : Fin d) (x : X) := fderiv ℝ q x (Euclidean.basis i) • Euclidean.basis i
  have hv (i : Fin d) : MemLp (v i) 2 volume :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (Euclidean.basis i)).comp_memLp'
      (hi (Euclidean.basis i))
  apply (sums_mem v hv Finset.univ).ae_eq
  exact .of_forall fun x => by
    ext k
    change (PiLp.proj 2 (fun _ : Fin d => ℝ) k : X →L[ℝ] ℝ)
      (∑ i : Fin d, v i x) = fderiv ℝ q x (Euclidean.basis k)
    rw [map_sum]
    simp [v, Euclidean.basis, PiLp.smul_apply, EuclideanSpace.single_apply]

end PressureSpatial

theorem SliceBounds.spatial {t : ℝ} (b : SliceBounds u t) :
    ContDiff ℝ ∞ (recoveredPressure u t) :=
  Complex.reCLM.contDiff.comp (PressureSpatial.inverse_smooth b.moments)

theorem SliceBounds.gradient {t : ℝ} (b : SliceBounds u t) :
    MemLp (Euclidean.gradient (recoveredPressure u t)) 2 volume := by
  obtain ⟨C, hC⟩ := pressureModes_bounded (u t)
  exact PressureSpatial.gradient_mem b.integrable b.moments hC

theorem SliceBounds.pressure_mem {t : ℝ} (b : SliceBounds u t) :
    MemLp (recoveredPressure u t) 2 volume :=
  Complex.reCLM.comp_memLp' (inverse_mem_two _ b.integrable b.square)

theorem SliceBounds.force_ae {t : ℝ} (b : SliceBounds u t) (ν : ℝ)
    (ht : t ∈ Ico (0 : ℝ) H) (hu : ContDiff ℝ ∞ (u t)) :
    forceClass ν H u t =ᵐ[volume] fun x => ν • Euclidean.laplacian (u t) x -
      advect (u t) x - Euclidean.gradient (recoveredPressure u t) x := by
  have hl : diffusionClass H u t =ᵐ[volume] Euclidean.laplacian (u t) :=
    classOn_ae (v := fun s => Euclidean.laplacian (u s)) ht b.jets.lap_mem
  have hb : transportClass H u t =ᵐ[volume] advect (u t) :=
    classOn_ae (v := fun s => advect (u s)) ht (b.jets.advect_mem hu)
  have hg : gradientClass H u t =ᵐ[volume] Euclidean.gradient (recoveredPressure u t) :=
    classOn_ae (v := fun s => Euclidean.gradient (recoveredPressure u s)) ht b.gradient
  unfold forceClass
  filter_upwards [Lp.coeFn_sub (ν • diffusionClass H u t - transportClass H u t)
      (gradientClass H u t), Lp.coeFn_sub (ν • diffusionClass H u t) (transportClass H u t),
      Lp.coeFn_smul ν (diffusionClass H u t), hl, hb, hg] with x hs ht' hn hx hy hz
  simp only [hs, Pi.sub_apply, ht', hn, Pi.smul_apply, hx, hy, hz]

end MMSMPhysical.LocalNative.Deterministic
end
