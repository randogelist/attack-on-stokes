import Spine.Bridges.O3EuclideanSignedSlice
import Spine.Bridges.O3BesselJetReadout
import Spine.Bridges.EuclideanBessel

/-!
# O3.4: simultaneous whole-space H¹ approximation of a weak field

Use the order-one normalized Plancherel coordinate of the original
L² field and its supplied weak gradient. Approximate this coordinate
by Schwartz spectra, multiply by the inverse Bessel symbol, take
the inverse Fourier transform, then take the real part.

All first-derivative readouts are bounded multipliers on this one
coordinate. Thus the same smooth approximants converge to the
original field and every original gradient component in L².
No solenoidality of these scalar-test auxiliaries is required.

Source candidate; not native compiler evidence.
-/
namespace AttackOnStokes.Bridges.O3EuclideanH1Tests

open MeasureTheory Set Filter FourierTransform
open scoped ENNReal FourierTransform SchwartzMap LineDeriv InnerProductSpace Topology ContDiff
open D3_QFB.EnergyPath WeakQFDimensional
open O3EuclideanCurlCore O3WeightedCompactCore O3BesselJetReadout
open O3BesselJetMultipliers (base base_pos base_one base_continuous angular angular_continuous CVec)

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

def root (d : ℕ) (x : Vec d) : ℝ := Real.sqrt (base d x)

theorem root_pos (d : ℕ) (x : Vec d) : 0<root d x :=
  Real.sqrt_pos.mpr (base_pos d x)

private theorem root_sq (d : ℕ) (x : Vec d) : root d x^2=base d x :=
  Real.sq_sqrt (base_pos d x).le

theorem inverse_symbol (d : ℕ) (x : Vec d) :
    EuclideanSobolev.symbol (-1:ℝ) x = (↑((root d x)⁻¹) : ℂ) := by
  change (↑(base d x^((-1:ℝ)/2)) : ℂ) = (↑((root d x)⁻¹) : ℂ)
  congr 1
  unfold root
  rw [Real.sqrt_eq_rpow,← Real.rpow_neg (base_pos d x).le]
  norm_num

/-- All actual value and first-derivative symbols divided by the
order-one Bessel weight have norm at most one. -/
theorem angular_le_root (d : ℕ) (j : Option (Fin d)) (x : Vec d) :
    ‖angular d j x‖≤root d x := by
  apply (sq_le_sq₀ (norm_nonneg _) (root_pos d x).le).mp
  rw [root_sq]
  cases j with
  | none =>
      simpa [angular] using base_one d x
  | some i =>
      unfold angular
      rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
        sq_abs,mul_pow]
      have h := pow_le_pow_left₀ (norm_nonneg (x i)) (PiLp.norm_apply_le x i) 2
      rw [Real.norm_eq_abs,sq_abs] at h
      change (2*Real.pi)^2*(x i)^2≤1+4*Real.pi^2*‖x‖^2
      nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (2*Real.pi))]

def symbol (d : ℕ) (j : Option (Fin d)) (x : Vec d) : ℂ :=
  angular d j x * EuclideanSobolev.symbol (-1:ℝ) x

theorem symbol_mem (d : ℕ) (j : Option (Fin d)) :
    MemLp (symbol d j) ∞ volume := by
  have hinv : Continuous (fun x : Vec d => (root d x)⁻¹) :=
    ((base_continuous d).sqrt).inv₀ (fun x => (root_pos d x).ne')
  have hs : Continuous (EuclideanSobolev.symbol (d:=d) (-1:ℝ)) := by
    have eq : EuclideanSobolev.symbol (d:=d) (-1:ℝ) =
        fun x => (↑((root d x)⁻¹) : ℂ) := funext (inverse_symbol d)
    rw [eq]
    exact Complex.continuous_ofReal.comp hinv
  apply memLp_top_of_bound
    ((angular_continuous d j).mul hs).aestronglyMeasurable 1
  exact .of_forall fun x => by
    rw [symbol,inverse_symbol,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (root_pos d x).le)]
    calc
      _ ≤ root d x*(root d x)⁻¹ :=
        mul_le_mul_of_nonneg_right (angular_le_root d j x) (inv_nonneg.mpr (root_pos d x).le)
      _ = 1 := mul_inv_cancel₀ (root_pos d x).ne'

def spectralJet (d : ℕ) (j : Option (Fin d)) :
    Spectrum d →L[ℝ] Spectrum d :=
  (ContinuousLinearMap.lsmul ℝ ℂ (E:=CVec d)).holderL volume ∞ 2 2
    ((symbol_mem d j).toLp (symbol d j))

theorem spectralJet_ae (d : ℕ) (j : Option (Fin d)) (q : Spectrum d) :
    (fun x => spectralJet d j q x)=ᵐ[volume] fun x => symbol d j x • q x := by
  let L : ℂ →L[ℝ] CVec d →L[ℝ] CVec d := ContinuousLinearMap.lsmul ℝ ℂ
  let c := (symbol_mem d j).toLp (symbol d j)
  filter_upwards [L.coeFn_holder (r:=2) c q,(symbol_mem d j).coeFn_toLp] with x h hc
  change L.holder 2 c q x=_
  rw [h,show c x=symbol d j x from hc]
  rfl

def invert (d : ℕ) : Spectrum d →L[ℝ] Field (euclidean d) :=
  ((realPart d).compLpL 2 volume).comp
    ((Lp.fourierTransformₗᵢ (Vec d) (CVec d)).symm.toContinuousLinearMap.restrictScalars ℝ)

def read (d : ℕ) (j : Option (Fin d)) : Spectrum d →L[ℝ] Field (euclidean d) :=
  (invert d).comp (spectralJet d j)

theorem invert_wholeFourier (d : ℕ) (u : Field (euclidean d)) :
    invert d (wholeFourier d u)=u := by
  unfold invert wholeFourier
  change (realPart d).compLp (𝓕⁻ (𝓕 ((complexify d).compLp u)))=u
  rw [fourierInv_fourier_eq]
  apply Lp.ext
  filter_upwards [(realPart d).coeFn_compLp ((complexify d).compLp u),
    (complexify d).coeFn_compLp u] with x hx hy
  rw [hx,hy,realPart_complexify]

/-- The order-one normalization is finite precisely using the
supplied first-gradient spectra. No derivative of the rough
representative is evaluated pointwise. -/
theorem normalized_mem (d : ℕ) (u : Field (euclidean d)) (G : Fin d → Field (euclidean d))
    (grad : ∀ᵐ x ∂volume,∀ i : Fin d,
      wholeFourier d (G i) x=angular d (some i) x • wholeFourier d u x) :
    MemLp (fun x => root d x • wholeFourier d u x) 2 volume := by
  have meas : AEStronglyMeasurable (fun x => root d x • wholeFourier d u x) volume :=
    ((base_continuous d).sqrt.aestronglyMeasurable).smul (Lp.aestronglyMeasurable (wholeFourier d u))
  apply (memLp_two_iff_integrable_sq_norm meas).mpr
  have H := ((Lp.memLp (wholeFourier d u)).integrable_norm_pow (p:=2) (by decide)).add
    (integrable_finsetSum Finset.univ fun i _ =>
      (Lp.memLp (wholeFourier d (G i))).integrable_norm_pow (p:=2) (by decide))
  apply H.congr
  filter_upwards [grad] with x hg
  rw [norm_smul,Real.norm_of_nonneg (root_pos d x).le,mul_pow,root_sq]
  simp only [hg,norm_smul,mul_pow,← Finset.sum_mul]
  have E : (∑ i : Fin d,‖angular d (some i) x‖^2)=4*Real.pi^2*‖x‖^2 := by
    simp only [angular,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
      Real.norm_eq_abs,sq_abs,mul_pow,← Finset.mul_sum,← EuclideanSpace.real_norm_sq_eq]
    ring
  rw [E]
  change ‖wholeFourier d u x‖^2+4*Real.pi^2*‖x‖^2*‖wholeFourier d u x‖^2 =
    (1+4*Real.pi^2*‖x‖^2)*‖wholeFourier d u x‖^2
  ring

/-- Decode the exact original field and each original derivative
from the same normalized spectrum. -/
theorem read_normalized (d : ℕ) (u : Field (euclidean d))
    (G : Fin d → Field (euclidean d))
    (grad : ∀ᵐ x ∂volume,∀ i : Fin d,
      wholeFourier d (G i) x=angular d (some i) x • wholeFourier d u x)
    (j : Option (Fin d)) :
    read d j ((normalized_mem d u G grad).toLp
      (fun x => root d x • wholeFourier d u x))=j.elim u G := by
  let q := (normalized_mem d u G grad).toLp (fun x => root d x • wholeFourier d u x)
  have E : spectralJet d j q=wholeFourier d (j.elim u G) := by
    apply Lp.ext
    filter_upwards [spectralJet_ae d j q,(normalized_mem d u G grad).coeFn_toLp,grad]
      with x h hq hg
    rw [h,show q x=root d x • wholeFourier d u x from hq,symbol,inverse_symbol,
      RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_smul,mul_assoc,
      ← Complex.ofReal_mul,inv_mul_cancel₀ (root_pos d x).ne',
      Complex.ofReal_one,mul_one]
    cases j with
    | none => simp [angular]
    | some i => exact (hg i).symm
  change invert d (spectralJet d j q)=_
  rw [E,invert_wholeFourier]

def inverseCore (d : ℕ) (z : CTest d) : CTest d :=
  𝓕⁻ (SchwartzMap.smulLeftCLM (CVec d) (EuclideanSobolev.symbol (-1:ℝ)) z)

def smoothCore (d : ℕ) (z : CTest d) : RTest d :=
  (inverseCore d z).postcompCLM (realPart d)

private theorem real_derivative (d : ℕ) (f : CTest d) (i : Fin d) :
    realJet (some i) (f.postcompCLM (realPart d)) =
      (LineDeriv.lineDerivOp (coordinateVector i) f).postcompCLM (realPart d) := by
  apply SchwartzMap.ext
  intro x
  rw [realJet,SchwartzMap.lineDerivOp_apply_eq_fderiv,SchwartzMap.postcompCLM_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]
  exact congrArg (fun L : Vec d →L[ℝ] Vec d => L (coordinateVector i))
    ((realPart d).hasFDerivAt.comp x (f.hasFDerivAt x)).fderiv

/-- The bounded readout agrees with the literal derivatives of the
smooth inverse core. -/
theorem read_core (d : ℕ) (j : Option (Fin d)) (z : CTest d) :
    read d j (z.toLp 2 volume)=(realJet j (smoothCore d z)).toLp 2 volume := by
  let B := SchwartzMap.smulLeftCLM (CVec d) (EuclideanSobolev.symbol (-1:ℝ)) z
  let Q : CTest d := match j with
    | none => B
    | some i => (2*Real.pi*Complex.I) •
        SchwartzMap.smulLeftCLM (CVec d) (inner ℝ · coordinateVector i) B
  have spec (x : Vec d) : Q x=symbol d j x • z x := by
    cases j with
    | none =>
        simp only [Q,B,symbol,angular,one_mul,
          SchwartzMap.smulLeftCLM_apply_apply (EuclideanSobolev.symbol_growth (-1))]
    | some i =>
        simp only [Q,B,SchwartzMap.smul_apply,
          SchwartzMap.smulLeftCLM_apply_apply (((innerSL ℝ).flip (coordinateVector i)).hasTemperateGrowth),
          SchwartzMap.smulLeftCLM_apply_apply (EuclideanSobolev.symbol_growth (-1))]
        rw [show inner ℝ x (coordinateVector i)=x i by
          simp [coordinateVector,EuclideanSpace.inner_single_right],
          RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_smul,smul_smul]
        congr 1
        unfold symbol angular
        push_cast
        ring
  have eq : spectralJet d j (z.toLp 2 volume)=Q.toLp 2 volume := by
    apply Lp.ext
    filter_upwards [spectralJet_ae d j (z.toLp 2 volume),z.coeFn_toLp 2 volume,
      Q.coeFn_toLp 2 volume] with x h hz hQ
    rw [h,hz,hQ,spec]
  have Qeq : (𝓕⁻ Q : CTest d).postcompCLM (realPart d)=realJet j (smoothCore d z) := by
    cases j with
    | none => rfl
    | some i =>
        rw [smoothCore,real_derivative,inverseCore,SchwartzMap.lineDerivOp_fourierInv_eq]
        rfl
  change invert d (spectralJet d j (z.toLp 2 volume))=_
  rw [eq]
  change (realPart d).compLp (𝓕⁻ (Q.toLp 2 volume))=_
  rw [SchwartzMap.toLp_fourierInv_eq,← Qeq]
  apply Lp.ext
  filter_upwards [(realPart d).coeFn_compLp ((𝓕⁻ Q : CTest d).toLp 2 volume),
    (𝓕⁻ Q : CTest d).coeFn_toLp 2 volume,
    ((𝓕⁻ Q : CTest d).postcompCLM (realPart d)).coeFn_toLp 2 volume] with x h hQ hf
  rw [h,hQ,hf]
  rfl

/-- Simultaneous strong H¹ approximation from the actual weak
gradient. The approximants are Schwartz, hence usable in the
extended smooth H¹ divergence test. -/
theorem approx_of_weakGradient (d : ℕ) (u : Field (euclidean d))
    (G : Fin d → Field (euclidean d))
    (v : Vec d → Vec d) (g : Fin d → Vec d → Vec d)
    (hu : (fun x => u x)=ᵐ[volume] v)
    (hG : ∀ i,(fun x => G i x)=ᵐ[volume] g i)
    (weak : weakGradient (euclidean d) v g) :
    ∃ f : ℕ → RTest d,
      ∀ j : Option (Fin d),
        Tendsto (fun n => (realJet j (f n)).toLp 2 volume) atTop (𝓝 (j.elim u G)) := by
  have grad : ∀ᵐ x ∂volume,∀ i : Fin d,
      wholeFourier d (G i) x=angular d (some i) x • wholeFourier d u x := by
    filter_upwards [QFAAdmissionGradient.weakGradient_fourier_ae u v g G hu hG weak] with x hx
    intro i
    rw [hx i,show inner ℝ x (EuclideanSpace.single i 1)=x i by
      simp [EuclideanSpace.inner_single_right]]
    congr 1
    unfold angular
    push_cast
    ring
  let q := (normalized_mem d u G grad).toLp (fun x => root d x • wholeFourier d u x)
  obtain ⟨z,hz,lim⟩ := mem_closure_iff_seq_limit.mp
    (SchwartzMap.denseRange_toLpCLM (E:=Vec d) (F:=CVec d) (μ:=volume) (p:=2)
      ENNReal.ofNat_ne_top q)
  choose c hc using hz
  have L : Tendsto (fun n => (c n : CTest d).toLp 2 volume) atTop (𝓝 q) := by
    apply lim.congr
    intro n
    exact (hc n).symm
  refine ⟨fun n => smoothCore d (c n),fun j => ?_⟩
  have H := (read d j).continuous.continuousAt.tendsto.comp L
  change Tendsto (fun n => read d j ((c n).toLp 2 volume)) atTop (𝓝 (read d j q)) at H
  rw [show read d j q=j.elim u G from read_normalized d u G grad j] at H
  simpa only [Function.comp_def,read_core] using H

#check @normalized_mem
#check @read_normalized
#check @approx_of_weakGradient
end
end AttackOnStokes.Bridges.O3EuclideanH1Tests
