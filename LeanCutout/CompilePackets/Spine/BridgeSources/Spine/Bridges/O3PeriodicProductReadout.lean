import Spine.Bridges.O3HomogeneousMixedProduct
import Spine.Bridges.O2PeriodicGradientReadout
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# O3.4: physical periodic product readout

Parseval with a modulated conjugate gives the Fourier coefficients
of the product of two L² fields. For the physical product energy
one factor is additionally bounded (as the native positive-time
classical reference is). No convergence of a pointwise Fourier series
of the rough energy field is needed.

Both input means vanish, but the PRODUCT zero mode is retained.
The mixed homogeneous convolution estimate therefore controls the
actual full L² product energy, not merely its mean-zero projection.

Candidate source; native compilation and the reference realization
are separate obligations.
-/
namespace AttackOnStokes.Bridges.O3PeriodicProductReadout

open MeasureTheory Set Filter
open scoped ENNReal ComplexConjugate BigOperators InnerProductSpace
open D3_QFB.EnergyPath WeakQFDimensional DimensionalGGHMMSM
open SobolevProduct O3RadialMoments
open UnitAddTorus AddCircle

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev Torus (d : ℕ) := UnitAddTorus (Fin d)
abbrev Mode (d : ℕ) := Fin d → ℤ
abbrev Scalar (d : ℕ) := Lp ℂ 2 (volume : Measure (Torus d))

private theorem char_norm (d : ℕ) (k : Mode d) (x : Torus d) :
    ‖mFourier k x‖ = 1 := by
  simp only [mFourier,fourier_apply,ContinuousMap.coe_mk,norm_prod,
    Circle.norm_coe,Finset.prod_const_one]

private theorem coeff_congr {d : ℕ} {f g : Torus d → ℂ}
    (h : f =ᵐ[volume] g) (k : Mode d) :
    mFourierCoeff f k = mFourierCoeff g k := by
  unfold mFourierCoeff
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

/-- The modulation is an actual L² element, not a formal Fourier
sequence. Its scalar coefficient reverses the frequency index. -/
def modConj {d : ℕ} (g : Scalar d) (k : Mode d) : Scalar d :=
  let f := fun x => mFourier k x * conj (g x)
  have hm : MemLp f 2 volume := by
    apply (Lp.memLp g).norm.mono'
      ((mFourier k).continuous.aestronglyMeasurable.mul
        (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g)))
    exact .of_forall fun x => by
      simp [f,norm_mul,char_norm]
  hm.toLp f

theorem modConj_ae {d : ℕ} (g : Scalar d) (k : Mode d) :
    (fun x => modConj g k x) =ᵐ[volume] fun x => mFourier k x * conj (g x) := by
  unfold modConj
  exact MemLp.coeFn_toLp _

theorem modConj_coeff {d : ℕ} (g : Scalar d) (k j : Mode d) :
    mFourierCoeff (modConj g k) j = conj (mFourierCoeff g (k-j)) := by
  rw [coeff_congr (modConj_ae g k) j]
  unfold mFourierCoeff
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  simp only [smul_eq_mul,map_mul,← mFourier_neg,← mul_assoc,← mFourier_add]
  have e : -j+k = -(-(k-j)) := by abel
  rw [e]

/-- Exact convolution for the physical L¹ product of two L² fields.
The sum is supplied by the actual multivariate Parseval theorem. -/
theorem product_hasSum {d : ℕ} (f g : Scalar d) (k : Mode d) :
    HasSum (fun j => mFourierCoeff f j * mFourierCoeff g (k-j))
      (mFourierCoeff (fun x => f x*g x) k) := by
  have H := hasSum_prod_mFourierCoeff (modConj g k) f
  have coeff (j : Mode d) :
      conj (mFourierCoeff (modConj g k) j)*mFourierCoeff f j =
        mFourierCoeff f j*mFourierCoeff g (k-j) := by
    rw [modConj_coeff]
    simp [mul_comm]
  have val : (∫ x, conj (modConj g k x)*f x) =
      mFourierCoeff (fun x => f x*g x) k := by
    unfold mFourierCoeff
    apply integral_congr_ae
    filter_upwards [modConj_ae g k] with x hx
    rw [hx]
    rw [map_mul,← mFourier_neg]
    simp only [smul_eq_mul,starRingEnd_self_apply] <;> ring
  rw [val] at H
  exact H.congr_fun coeff

theorem product_coeff_bound {d : ℕ} (f g : Scalar d) (k : Mode d) :
    ‖mFourierCoeff (fun x => f x*g x) k‖ₑ ≤
      envelope Measure.count (fun j => ‖mFourierCoeff f j‖ₑ)
        (fun j => ‖mFourierCoeff g j‖ₑ) k := by
  have H := product_hasSum f g k
  rw [← H.tsum_eq,envelope,lintegral_count]
  simpa only [enorm_mul] using
    (enorm_tsum_le_tsum_enorm (f:=fun j =>
      mFourierCoeff f j*mFourierCoeff g (k-j)))

private theorem energy_zero (d : ℕ) (u : Mode d → ℝ≥0∞) :
    energy Measure.count latticeRadius 0 u = ∑' k,u k^2 := by
  simp only [energy,factor,pow_zero,Real.sqrt_one,ENNReal.ofReal_one,
    one_mul,lintegral_count]

/-- Parseval for the literal product on full Haar measure.
The finiteness hypothesis is supplied by the bounded reference, not
deduced from a totalized integral. -/
theorem physical_product_energy {d : ℕ} (f g : Scalar d)
    (hp : MemLp (fun x => f x*g x) 2 volume) :
    ENNReal.ofReal (∫ x, ‖f x*g x‖^2) =
      energy Measure.count latticeRadius 0
        (fun k => ‖mFourierCoeff (fun x => f x*g x) k‖ₑ) := by
  let z := hp.toLp (fun x => f x*g x)
  have hz : (fun x => z x) =ᵐ[volume] fun x => f x*g x :=
    MemLp.coeFn_toLp hp
  have H := hasSum_sq_mFourierCoeff z
  have read : (∫ x, ‖z x‖^2) = ∫ x, ‖f x*g x‖^2 := by
    apply integral_congr_ae
    filter_upwards [hz] with x hx
    rw [hx]
  rw [← read,← H.tsum_eq,energy_zero,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) H.summable]
  congr 1
  funext k
  rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,coeff_congr hz]

/-- One finite spectral constant works for every scalar L² pair with
zero input means and an essentially bounded reference. The output
contains all frequencies, including k=0. -/
theorem periodic_scalar_product (n : ℕ) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧
      ∀ f g : Scalar (n+2), mFourierCoeff f 0=0 → mFourierCoeff g 0=0 →
        MemLp (fun x => g x) ∞ volume →
        MemLp (fun x => f x*g x) 2 volume ∧
        ENNReal.ofReal (∫ x, ‖f x*g x‖^2) ≤
          K*energy Measure.count latticeRadius 1 (fun k => ‖mFourierCoeff f k‖ₑ)*
            energy Measure.count latticeRadius (n+1) (fun k => ‖mFourierCoeff g k‖ₑ) := by
  obtain ⟨K,hK,bound⟩ := O3HomogeneousMixedProduct.periodic n
  refine ⟨K,hK,?_⟩
  intro f g hf hg hgb
  have hp : MemLp (fun x => f x*g x) 2 volume := hgb.mul' (Lp.memLp f)
  refine ⟨hp,?_⟩
  rw [physical_product_energy f g hp]
  apply le_trans _ (bound _ _ (by simp [hf]) (by simp [hg]))
  unfold energy
  apply lintegral_mono
  intro k
  exact pow_le_pow_left'
    (mul_le_mul_right (product_coeff_bound f g k) _) 2

#check @product_hasSum
#check @physical_product_energy
#check @periodic_scalar_product
end
end AttackOnStokes.Bridges.O3PeriodicProductReadout
