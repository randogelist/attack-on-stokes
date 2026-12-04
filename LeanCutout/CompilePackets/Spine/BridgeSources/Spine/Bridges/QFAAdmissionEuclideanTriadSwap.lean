import Spine.Bridges.QFAAdmissionFarUltraviolet
import Spine.Bridges.QFAAdmissionTransverse
import Spine.Bridges.FluxAlgebra
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# O1/M3: Euclidean signed triad swap

The exact Fourier transfer for a complex L2 spectrum b is

  T(k,j)=2 Re[-i <wave(k),b(j)> <b(k),b(k-j)>],

where the complex inner product is conjugate linear in the first
slot. For a real solenoidal field this is the signed negative
convection energy kernel: the Leray projector drops out when paired
with the transverse output. The native waveVector contains 2*pi.

The involution tau(k,j)=(k-j,-j) preserves product volume.
Reality and transversality give T(tau)=-T. An invariant mask,
including the all-high mask and its finite annular restriction,
preserves this skew identity.

For a finite cap the original signed work uses minus the complement
coefficient. That integral is absolutely integrable for L2 spectra:
at each output k the two input factors cost at most ||b||_2^2 by
Cauchy--Schwarz; the remaining output factor is L1 on the bounded
disk. Thus the exact cap-difference identity uses no unjustified
infinite cubic cancellation. The two exchanged output weights
appear with their difference, not their sum.

This file provides candidate proofs of product-volume reindexing,
pointwise and a.e. transfer skew, finite-cap integrability, and the
signed integral identity. The spectral reality premise is explicit.
For wholeFourier of real L2 data, reality follows by the same
Schwartz density/conjugation argument as EuclideanSobolev, but the
vector native adapter is not included in this file. Native
transversality is supplied by path_fourier_transverse.

The final relative-gap estimate shows a suppression factor
((1+delta)^m-1) when the two exchanged radii differ by at most
delta*(1+min radius). Equal radii, and two radii beyond the flat
cap, make the signed coefficient exactly zero. This does not bound
the remaining absolute cubic budget uniformly in the cap or give
the missing temporal depletion. All statements are uncompiled
proof-source candidates, not a work or final-certification receipt.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace AttackOnStokes.Bridges.QFAAdmissionEuclideanTriadSwap

open MeasureTheory Set Filter FourierTransform
open scoped ENNReal InnerProductSpace ComplexConjugate Topology
open D3_QFB.EnergyPath WeakQFDimensional
open QFAAdmissionO1 QFAAdmissionGradient QFAAdmissionFarUltraviolet
open QFAAdmissionMixedCascade QFAAdmissionTransverse

noncomputable section

abbrev Pair (d : ℕ) := Vec d × Vec d
abbrev pairVolume (d : ℕ) : Measure (Pair d) :=
  (volume : Measure (Vec d)).prod volume

/-- The actual continuous-frequency triad involution. -/
def swapTriad (d : ℕ) : Pair d ≃ᵐ Pair d where
  toEquiv := {
    toFun := fun x => (x.1-x.2,-x.2)
    invFun := fun x => (x.1-x.2,-x.2)
    left_inv := by intro x; ext <;> simp <;> abel
    right_inv := by intro x; ext <;> simp <;> abel }
  measurable_toFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd.neg
  measurable_invFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd.neg

theorem swap_preserving (d : ℕ) :
    MeasurePreserving (swapTriad d) (pairVolume d) (pairVolume d) := by
  let μ : Measure (Vec d) := volume
  have hs : MeasurePreserving (Prod.swap : Pair d → Pair d) (μ.prod μ) (μ.prod μ) :=
    measurePreserving_swap
  have h : MeasurePreserving (fun x : Pair d => (-x.1,x.2-x.1))
      (μ.prod μ) (μ.prod μ) :=
    (Measure.measurePreserving_neg μ).skew_product
      (g:=fun j k : Vec d => k-j)
      (by change Measurable (fun x : Pair d => x.2-x.1); fun_prop)
      (.of_forall fun j => by
        simpa only [sub_eq_add_neg] using (measurePreserving_add_right μ (-j)).map_eq)
  have he := hs.comp (h.comp hs)
  change MeasurePreserving (fun x : Pair d => (x.1-x.2,-x.2)) (μ.prod μ) (μ.prod μ)
  exact he

def allHigh (d : ℕ) (K : ℝ) (x : Pair d) : Prop :=
  K < radius x.1 ∧ K < radius x.2 ∧ K < radius (x.1-x.2)

def annular (d : ℕ) (K R : ℝ) (x : Pair d) : Prop :=
  allHigh d K x ∧ radius x.1 ≤ R ∧ radius x.2 ≤ R ∧ radius (x.1-x.2) ≤ R

theorem allHigh_swap (d : ℕ) (K : ℝ) (x : Pair d) :
    allHigh d K (swapTriad d x) ↔ allHigh d K x := by
  change (K < radius (x.1-x.2) ∧ K < radius (-x.2) ∧
    K < radius (x.1-x.2-(-x.2))) ↔ _
  rw [radius_neg,show x.1-x.2-(-x.2)=x.1 by abel]
  unfold allHigh
  tauto

theorem annular_swap (d : ℕ) (K R : ℝ) (x : Pair d) :
    annular d K R (swapTriad d x) ↔ annular d K R x := by
  unfold annular
  rw [allHigh_swap]
  change (allHigh d K x ∧ radius (x.1-x.2) ≤ R ∧ radius (-x.2) ≤ R ∧
    radius (x.1-x.2-(-x.2)) ≤ R) ↔ _
  rw [radius_neg,show x.1-x.2-(-x.2)=x.1 by abel]
  tauto

private theorem radius_continuous (d : ℕ) : Continuous (radius (d:=d)) := by
  unfold radius
  fun_prop

theorem measurable_allHigh (d : ℕ) (K : ℝ) :
    MeasurableSet {x : Pair d | allHigh d K x} := by
  have h := (radius_continuous d).measurable
  exact (measurableSet_lt measurable_const (h.comp measurable_fst)).inter
    ((measurableSet_lt measurable_const (h.comp measurable_snd)).inter
      (measurableSet_lt measurable_const (h.comp (measurable_fst.sub measurable_snd))))

private theorem wave_sub {d : ℕ} (k j : Vec d) :
    waveVector (k-j)=waveVector k-waveVector j := by
  simp [waveVector,smul_sub,map_sub]

private theorem wave_real {d : ℕ} (k : Vec d) :
    FourierProjection.conjugate d (waveVector k)=waveVector k := by
  apply PiLp.ext
  intro i
  change conj (complexify d ((2*Real.pi:ℝ) • k) i) =
    complexify d ((2*Real.pi:ℝ) • k) i
  change conj (((((2*Real.pi:ℝ) • k) i):ℝ):ℂ) =
    (((((2*Real.pi:ℝ) • k) i):ℝ):ℂ)
  exact Complex.conj_ofReal _

theorem wave_transverse {d : ℕ} (j : Vec d) (v : CVec d)
    (h : ∑ i : Fin d, (j i : ℂ)*v i=0) :
    ⟪waveVector j,v⟫_ℂ=0 := by
  have he : ⟪waveVector j,v⟫_ℂ =
      (2*(Real.pi:ℂ))*(∑ i : Fin d, (j i:ℂ)*v i) := by
    rw [PiLp.inner_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change v i * conj (((2*Real.pi*(j i):ℝ):ℂ)) =
      (2*(Real.pi:ℂ))*((j i:ℂ)*v i)
    simp only [Complex.conj_ofReal,Complex.ofReal_mul,Complex.ofReal_ofNat]
    ring
  rw [he,h,mul_zero]

/-- Signed energy-transfer density, without the output multiplier. -/
def transfer {d : ℕ} (b : CL2 d) (x : Pair d) : ℝ :=
  2*((-Complex.I)*⟪waveVector x.1,b x.2⟫_ℂ*
    ⟪b x.1,b (x.1-x.2)⟫_ℂ).re

theorem transfer_swap_at {d : ℕ} (b : CL2 d) (x : Pair d)
    (hreal : b (-x.2)=FourierProjection.conjugate d (b x.2))
    (htrans : ⟪waveVector x.2,b x.2⟫_ℂ=0) :
    transfer b (swapTriad d x)=-transfer b x := by
  let k := x.1
  let j := x.2
  have hs : ⟪waveVector (k-j),b (-j)⟫_ℂ =
      conj ⟪waveVector k,b j⟫_ℂ := by
    rw [show b (-j)=FourierProjection.conjugate d (b j) from hreal]
    calc
      _ = ⟪FourierProjection.conjugate d (waveVector (k-j)),
        FourierProjection.conjugate d (b j)⟫_ℂ := by rw [wave_real]
      _ = conj ⟪waveVector (k-j),b j⟫_ℂ :=
        FluxAlgebra.conjugate_inner _ _
      _ = _ := by rw [wave_sub,inner_sub_left,htrans,sub_zero]
  have hi : ⟪b (k-j),b k⟫_ℂ=conj ⟪b k,b (k-j)⟫_ℂ :=
    (inner_conj_symm _ _).symm
  change 2*((-Complex.I)*⟪waveVector (k-j),b (-j)⟫_ℂ*
    ⟪b (k-j),b (k-j-(-j))⟫_ℂ).re =
    -(2*((-Complex.I)*⟪waveVector k,b j⟫_ℂ*⟪b k,b (k-j)⟫_ℂ).re)
  rw [show k-j-(-j)=k by abel,hs,hi]
  simp [Complex.mul_re,Complex.mul_im] <;> ring

/-- Pull the native a.e. frequency constraints into product volume
through the advector slot. No choice of a common pointwise
representative for all frequencies is required. -/
theorem transfer_swap_ae {d : ℕ} (b : CL2 d)
    (hreal : ∀ᵐ j : Vec d ∂volume,
      b (-j)=FourierProjection.conjugate d (b j))
    (htrans : ∀ᵐ j : Vec d ∂volume, ∑ i : Fin d, (j i:ℂ)*b j i=0) :
    ∀ᵐ x ∂pairVolume d, transfer b (swapTriad d x)=-transfer b x := by
  have hq : QuasiMeasurePreserving (Prod.snd : Pair d → Vec d)
      (pairVolume d) volume := quasiMeasurePreserving_snd
  filter_upwards [hq.ae hreal,hq.ae htrans] with x hr ht
  exact transfer_swap_at b x hr (wave_transverse x.2 _ ht)

theorem transfer_bound {d : ℕ} (b : CL2 d) (x : Pair d) :
    ‖transfer b x‖ ≤
      radius x.1*‖b x.1‖*(‖b x.2‖^2+‖b (x.1-x.2)‖^2) := by
  let A := ⟪waveVector x.1,b x.2⟫_ℂ
  let B := ⟪b x.1,b (x.1-x.2)⟫_ℂ
  have hA : ‖A‖ ≤ radius x.1*‖b x.2‖ := by
    dsimp [A]
    rw [← waveVector_norm]
    exact norm_inner_le_norm _ _
  have hB : ‖B‖ ≤ ‖b x.1‖*‖b (x.1-x.2)‖ :=
    norm_inner_le_norm _ _
  calc
    ‖transfer b x‖ = 2*|(((-Complex.I)*A)*B).re| := by
      unfold transfer
      rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2),Real.norm_eq_abs]
    _ ≤ 2*‖((-Complex.I)*A)*B‖ :=
      mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
    _ = 2*(‖A‖*‖B‖) := by simp [norm_mul]
    _ ≤ 2*((radius x.1*‖b x.2‖)*(‖b x.1‖*‖b (x.1-x.2)‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hA hB (norm_nonneg _) (by positivity)) (by norm_num)
    _ ≤ _ := by
      have h : 2*‖b x.2‖*‖b (x.1-x.2)‖ ≤ ‖b x.2‖^2+‖b (x.1-x.2)‖^2 := by
        nlinarith only [sq_nonneg (‖b x.2‖-‖b (x.1-x.2)‖)]
      convert mul_le_mul_of_nonneg_left h
        (mul_nonneg (radius_nonneg x.1) (norm_nonneg (b x.1))) using 1 <;> ring

/-- The complement coefficient has bounded output support. -/
def capCoefficient (m : ℕ) (L : ℝ) {d : ℕ} (x : Pair d) : ℝ :=
  -(complement m L (radius x.1))

def outputDisk (d : ℕ) (L : ℝ) : Set (Vec d) :=
  {k | radius k ≤ L}

theorem outputDisk_compact (d : ℕ) (L : ℝ) :
    IsCompact (outputDisk d L) := by
  have he : outputDisk d L = Metric.closedBall 0 (L/(2*Real.pi)) := by
    ext x
    change 2*Real.pi*‖x‖ ≤ L ↔ x ∈ Metric.closedBall 0 (L/(2*Real.pi))
    rw [Metric.mem_closedBall,dist_zero_right,le_div_iff₀ (by positivity : 0<2*Real.pi)]
    rw [mul_comm ‖x‖]
  rw [he]
  exact isCompact_closedBall _ _

private theorem coefficient_abs_bound {d : ℕ} (m : ℕ) {L : ℝ}
    (hL : 0 ≤ L) (x : Pair d) :
    ‖capCoefficient m L x‖ ≤ (1+L)^m := by
  unfold capCoefficient complement ceiling
  rw [norm_neg,Real.norm_of_nonneg (complement_nonneg m L (radius x.1))]
  exact sub_le_self _ (cap_nonneg m hL (radius_nonneg x.1))

/-- The cutoff makes the original cubic work absolutely integrable.
There is no assumption of L1 for the unrestricted spectrum. -/
theorem capped_integrable {d : ℕ} (b : CL2 d) (m : ℕ) {L : ℝ}
    (hL : 0 ≤ L) :
    Integrable (fun x : Pair d => capCoefficient m L x*transfer b x) (pairVolume d) := by
  let B := outputDisk d L
  let C := (1+L)^m*L
  let v (k : Vec d) := B.indicator (fun k => ‖b k‖) k
  let e (j : Vec d) := ‖b j‖^2
  have hB : MeasurableSet B := (outputDisk_compact d L).measurableSet
  letI : IsFiniteMeasure ((volume : Measure (Vec d)).restrict B) :=
    isFiniteMeasure_restrict.mpr (outputDisk_compact d L).measure_lt_top.ne
  have hv : Integrable v volume := by
    unfold v
    exact (((Lp.memLp b).norm.restrict B).integrable (by norm_num)).indicator hB
  have he : Integrable e volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable b)).mp (Lp.memLp b)
  have hm (k : Vec d) : 0 ≤ v k := by
    by_cases hk : k ∈ B
    · change 0 ≤ B.indicator (fun k => ‖b k‖) k
      rw [indicator_of_mem hk]
      exact norm_nonneg _
    · change 0 ≤ B.indicator (fun k => ‖b k‖) k
      rw [indicator_of_notMem hk]
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let major (x : Pair d) := (C*v x.1)*(e x.2+e (x.1-x.2))
  have hmv : Measurable v := by
    unfold v
    exact (Lp.stronglyMeasurable b).norm.measurable.indicator hB
  have hme : Measurable e := (Lp.stronglyMeasurable b).norm.measurable.pow_const 2
  have hmajor : Measurable major :=
    (measurable_const.mul (hmv.comp measurable_fst)).mul
      ((hme.comp measurable_snd).add (hme.comp (measurable_fst.sub measurable_snd)))
  have rows (k : Vec d) : Integrable (fun j => major (k,j)) volume :=
    (he.add (he.comp_sub_left k)).const_mul _
  have hrow (k : Vec d) :
      (∫ j : Vec d, ‖major (k,j)‖) = (2*C*(∫ j : Vec d,e j))*v k := by
    have nonneg (j : Vec d) : 0 ≤ major (k,j) :=
      mul_nonneg (mul_nonneg hC (hm k)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    simp_rw [Real.norm_of_nonneg (nonneg _)]
    change (∫ j : Vec d, (C*v k)*(e j+e (k-j))) = _
    rw [integral_const_mul,integral_add he (he.comp_sub_left k),
      integral_sub_left_eq_self e volume k]
    ring
  have hI : Integrable major (pairVolume d) := by
    apply (integrable_prod_iff hmajor.aestronglyMeasurable).mpr
    exact ⟨.of_forall rows,by
      simp_rw [hrow]
      exact hv.const_mul _⟩
  have hb : Measurable (fun x : Vec d => b x) := (Lp.stronglyMeasurable b).measurable
  have hw : Measurable (fun x : Vec d => waveVector x) := by
    unfold waveVector
    fun_prop
  have ht : Measurable (transfer b) := by
    unfold transfer
    fun_prop
  have hc : Measurable (capCoefficient (d:=d) m L) := by
    have hr : Continuous (fun x : Pair d => radius x.1) :=
      (radius_continuous d).comp continuous_fst
    unfold capCoefficient complement ceiling cap
    exact (continuous_const.sub (((continuous_const.add hr).pow m).min
      continuous_const)).neg.measurable
  apply hI.mono' (hc.mul ht).aestronglyMeasurable
  filter_upwards with x
  by_cases hx : x.1 ∈ B
  · have hR : radius x.1 ≤ L := hx
    have he' : v x.1=‖b x.1‖ := indicator_of_mem hx _
    rw [norm_mul]
    calc
      _ ≤ (1+L)^m*(radius x.1*‖b x.1‖*(e x.2+e (x.1-x.2))) :=
        mul_le_mul (coefficient_abs_bound m hL x) (transfer_bound b x)
          (norm_nonneg _) (by positivity)
      _ ≤ (1+L)^m*(L*‖b x.1‖*(e x.2+e (x.1-x.2))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hR (norm_nonneg _))
            (add_nonneg (sq_nonneg _) (sq_nonneg _))) (by positivity)
      _ = major x := by dsimp [major,C]; rw [he']; ring
  · have hR : L ≤ radius x.1 := le_of_lt (lt_of_not_ge hx)
    have he' : v x.1=0 := indicator_of_notMem hx _
    rw [capCoefficient,complement_zero m hL hR,neg_zero,zero_mul,norm_zero]
    exact mul_nonneg (mul_nonneg hC (hm x.1)) (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Reindex an integrable signed kernel under the actual
volume-preserving involution. The result is a genuine integral,
not the difference of two undefined infinite works. -/
theorem paired_integral {d : ℕ} (a T : Pair d → ℝ)
    (skew : ∀ᵐ x ∂pairVolume d, T (swapTriad d x)=-T x)
    (hi : Integrable (fun x => a x*T x) (pairVolume d)) :
    Integrable (fun x => (1/2:ℝ)*(a x-a (swapTriad d x))*T x) (pairVolume d) ∧
      (∫ x, (1/2:ℝ)*(a x-a (swapTriad d x))*T x ∂pairVolume d) =
        ∫ x, a x*T x ∂pairVolume d := by
  let f (x : Pair d) := a x*T x
  let g (x : Pair d) := a (swapTriad d x)*T (swapTriad d x)
  let h (x : Pair d) := a (swapTriad d x)*T x
  have hg : Integrable g (pairVolume d) :=
    (swap_preserving d).integrable_comp_of_integrable hi
  have hgi : (∫ x, g x ∂pairVolume d) = ∫ x, f x ∂pairVolume d :=
    (swap_preserving d).integral_comp (swapTriad d).measurableEmbedding f
  have eq : h =ᵐ[pairVolume d] fun x => -g x := by
    filter_upwards [skew] with x hx
    dsimp [h,g]
    rw [hx,mul_neg,neg_neg]
  have hh : Integrable h (pairVolume d) := hg.neg.congr eq.symm
  have hhi : (∫ x,h x ∂pairVolume d) = -(∫ x,f x ∂pairVolume d) := by
    rw [integral_congr_ae eq,integral_neg,hgi]
  have e : (fun x => (1/2:ℝ)*(a x-a (swapTriad d x))*T x) =
      fun x => (1/2:ℝ)*(f x-h x) := by
    funext x
    dsimp [f,h]
    ring
  rw [e]
  refine ⟨(hi.sub hh).const_mul _,?_⟩
  rw [integral_const_mul,integral_sub hi hh,hhi]
  ring

/-- The all-high mask is invariant under input exchange. The actual
unprojected signed energy kernel is used; for transverse output
this is also the projected kernel's energy pairing. -/
theorem cap_difference_allHigh {d : ℕ} (b : CL2 d) (m : ℕ)
    {K L : ℝ} (hL : 0 ≤ L)
    (hreal : ∀ᵐ j : Vec d ∂volume,
      b (-j)=FourierProjection.conjugate d (b j))
    (htrans : ∀ᵐ j : Vec d ∂volume, ∑ i : Fin d, (j i:ℂ)*b j i=0) :
    let U := ({x : Pair d | allHigh d K x} : Set (Pair d)).indicator (transfer b)
    Integrable (fun x => (1/2:ℝ)*(cap m L (radius x.1)-
      cap m L (radius (x.1-x.2)))*U x) (pairVolume d) ∧
    (∫ x, (1/2:ℝ)*(cap m L (radius x.1)-cap m L (radius (x.1-x.2)))*U x
      ∂pairVolume d) = ∫ x, capCoefficient m L x*U x ∂pairVolume d := by
  let S : Set (Pair d) := {x | allHigh d K x}
  let U := S.indicator (transfer b)
  have skew : ∀ᵐ x ∂pairVolume d, U (swapTriad d x)=-U x := by
    filter_upwards [transfer_swap_ae b hreal htrans] with x hx
    by_cases h : x ∈ S
    · have h' : swapTriad d x ∈ S := (allHigh_swap d K x).mpr h
      change S.indicator (transfer b) (swapTriad d x) = -S.indicator (transfer b) x
      rw [indicator_of_mem h',indicator_of_mem h,hx]
    · have h' : swapTriad d x ∉ S := fun q => h ((allHigh_swap d K x).mp q)
      change S.indicator (transfer b) (swapTriad d x) = -S.indicator (transfer b) x
      rw [indicator_of_notMem h',indicator_of_notMem h,neg_zero]
  have hi : Integrable (fun x => capCoefficient m L x*U x) (pairVolume d) := by
    have h := (capped_integrable b m hL).indicator (measurable_allHigh d K)
    refine h.congr (.of_forall fun x => ?_)
    change S.indicator (fun x => capCoefficient m L x*transfer b x) x =
      capCoefficient m L x*S.indicator (transfer b) x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx,indicator_of_mem hx]
    · rw [indicator_of_notMem hx,indicator_of_notMem hx,mul_zero]
  have H := paired_integral (capCoefficient m L) U skew hi
  have eq (x : Pair d) : capCoefficient m L x-capCoefficient m L (swapTriad d x) =
      cap m L (radius x.1)-cap m L (radius (x.1-x.2)) := by
    change -(ceiling m L-cap m L (radius x.1))-
      (-(ceiling m L-cap m L (radius (x.1-x.2)))) = _
    ring
  simp_rw [eq] at H
  exact H

/-- Relative radial width controls the exact cap difference,
uniformly in the upper cutoff. -/
theorem relative_cap_comparison (m : ℕ) {L r s δ : ℝ}
    (hL : 0 ≤ L) (hr : 0 ≤ r) (hs : 0 ≤ s) (hδ : 0 ≤ δ)
    (h : 1+r ≤ (1+δ)*(1+s)) :
    cap m L r ≤ (1+δ)^m*cap m L s := by
  have H : (1+r)^m ≤ (1+δ)^m*(1+s)^m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) h _
  have B : (1+L)^m ≤ (1+δ)^m*(1+L)^m :=
    le_mul_of_one_le_left (pow_nonneg (by linarith) _) (one_le_pow₀ (by linarith))
  unfold cap
  by_cases h' : (1+s)^m ≤ (1+L)^m
  · rw [min_eq_left h']
    exact (min_le_left _ _).trans H
  · rw [min_eq_right (le_of_not_ge h')]
    exact (min_le_right _ _).trans B

theorem relative_cap_gap (m : ℕ) {L r s δ : ℝ}
    (hL : 0 ≤ L) (hr : 0 ≤ r) (hs : 0 ≤ s) (hδ : 0 ≤ δ)
    (h : |r-s| ≤ δ*(1+min r s)) :
    |cap m L r-cap m L s| ≤
      ((1+δ)^m-1)*min (cap m L r) (cap m L s) := by
  have mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
      cap m L x ≤ cap m L y :=
    min_le_min (pow_le_pow_left₀ (by linarith) (by linarith) m) le_rfl
  rcases le_total s r with hsr | hrs
  · rw [min_eq_right hsr,abs_of_nonneg (sub_nonneg.mpr hsr)] at h
    have hp : 1+r ≤ (1+δ)*(1+s) := by nlinarith only [h]
    have hc := relative_cap_comparison m hL hr hs hδ hp
    have hm := mono hs hsr
    rw [abs_of_nonneg (sub_nonneg.mpr hm),min_eq_right hm]
    calc
      _ ≤ (1+δ)^m*cap m L s-cap m L s := sub_le_sub_right hc _
      _ = _ := by ring
  · rw [min_eq_left hrs,abs_of_nonpos (sub_nonpos.mpr hrs)] at h
    have hp : 1+s ≤ (1+δ)*(1+r) := by nlinarith only [h]
    have hc := relative_cap_comparison m hL hs hr hδ hp
    have hm := mono hr hrs
    rw [abs_of_nonpos (sub_nonpos.mpr hm),min_eq_left hm,neg_sub]
    calc
      _ ≤ (1+δ)^m*cap m L r-cap m L r := sub_le_sub_right hc _
      _ = _ := by ring

#check @swap_preserving
#check @transfer_swap_ae
#check @capped_integrable
#check @cap_difference_allHigh
#check @relative_cap_gap

end
end AttackOnStokes.Bridges.QFAAdmissionEuclideanTriadSwap
