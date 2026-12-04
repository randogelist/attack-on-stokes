import Spine.Bridges.O3PeriodicProductReadout
import Spine.Bridges.HomogeneousDiagonal
import Spine.Bridges.O3CrossEnergy

/-!
# O3.4: periodic physical vector product and half-order interpolation

The scalar product estimate is applied to the literal components of
the original physical L² vectors. Their Fourier energies are bounded
by the native MMSM charges. The error half-order charge is then
interpolated from the actual kinetic energy and weak gradient readout.

Only a bounded reference slice is required for product membership.
No extra bound on the error velocity in L-infinity is assumed.
The positive-time graph reference and the cross-test limit still
need their separate physical realization. Uncompiled candidate.
-/
namespace AttackOnStokes.Bridges.O3PeriodicVectorProduct

open MeasureTheory Set Filter
open scoped ENNReal BigOperators InnerProductSpace
open D3_QFB.EnergyPath WeakQFDimensional DimensionalGGHMMSM
open O3PeriodicProductReadout O3RadialMoments SobolevProduct
open O2PeriodicKineticCalibration

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem rho_nonneg {d : ℕ} (k : Mode d) : 0 ≤ latticeRadius k := by
  unfold latticeRadius CriticalKernel.length
  positivity

private theorem factor_sq (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    factor m r ^ 2 = ENNReal.ofReal (r^m) := by
  rw [factor,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt (pow_nonneg hr _)]

private def coord (d : ℕ) (i : Fin d) : Vec d →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin d => ℝ) i)

def coordinate (d : ℕ) (u : Field (periodic d)) (i : Fin d) : Scalar d :=
  (coord d i).compLp u

theorem coordinate_ae (d : ℕ) (u : Field (periodic d)) (i : Fin d) :
    (fun x => coordinate d u i x) =ᵐ[volume] fun x => (u x i : ℂ) :=
  (coord d i).coeFn_compLp u

theorem coordinate_coeff (d : ℕ) (u : Field (periodic d))
    (i : Fin d) (k : Mode d) :
    UnitAddTorus.mFourierCoeff (coordinate d u i) k = (torusFourier d u k) i :=
  (coefficient_coordinate d u i k).symm

/-- Exact coefficient at zero for the actual mean, with the original
Haar normalization. -/
theorem zero_mode (d : ℕ) (u : Field (periodic d))
    (h : (∫ x, u x ∂(periodic d).μ) = 0) : torusFourier d u 0 = 0 := by
  have hi : Integrable (fun x => u x) (periodic d).μ :=
    (Lp.memLp u).integrable (by norm_num)
  unfold torusFourier
  simp only [neg_zero,UnitAddTorus.mFourier_zero,ContinuousMap.one_apply,one_smul]
  rw [(complexify d).integral_comp_comm hi,h,map_zero]

theorem vector_charge (d m : ℕ) (u : Field (periodic d))
    (h0 : torusFourier d u 0=0) :
    energy Measure.count latticeRadius m (fun k => ‖torusFourier d u k‖ₑ) =
      torusSq d m u := by
  unfold energy torusSq
  rw [lintegral_count]
  congr 1
  funext k
  by_cases hk : k=0
  · subst k
    simp [h0]
  · rw [if_neg hk,mul_pow,factor_sq _ (rho_nonneg k),
      ← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (pow_nonneg (rho_nonneg k) _)]
    rfl

theorem coordinate_charge_le (d m : ℕ) (u : Field (periodic d))
    (h0 : torusFourier d u 0=0) (i : Fin d) :
    energy Measure.count latticeRadius m
      (fun k => ‖UnitAddTorus.mFourierCoeff (coordinate d u i) k‖ₑ) ≤
      torusSq d m u := by
  rw [← vector_charge d m u h0]
  unfold energy
  apply lintegral_mono
  intro k
  rw [coordinate_coeff]
  apply pow_le_pow_left'
  apply mul_le_mul_left
  simpa only [← ofReal_norm] using
    ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le (torusFourier d u k) i)

/-- The half-order error charge is controlled by kinetic energy and
the actual weak gradient. The coefficient at zero is excluded by the
physical mean-zero condition. -/
theorem half_charge (d : ℕ) (u : Field (periodic d))
    (g : Fin d → Field (periodic d)) (h0 : torusFourier d u 0=0)
    (read : GradientReadout d u g) :
    (torusSq d 1 u)^2 ≤
      ENNReal.ofReal (‖u‖^2)*ENNReal.ofReal (∑ i,‖g i‖^2) := by
  have hz : torusSq d 0 u ≤ ENNReal.ofReal (‖u‖^2) := by
    rw [O2PeriodicSignedWork.torusSq_modes,ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro S
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun k _ => O2PeriodicSignedWork.modeSq_nonneg d 0 u k)]
    exact ENNReal.ofReal_le_ofReal (native_bessel d u S)
  have hg := lowCharge_le_gradient d 2 (by decide) u g read
  have interp := HomogeneousDiagonal.interpolation
    (Measure.count : Measure (Mode d)) latticeRadius (measurable_of_countable _)
    rho_nonneg 0 (fun k => ‖torusFourier d u k‖ₑ) (measurable_of_countable _)
  rw [vector_charge d 1 u h0,vector_charge d 0 u h0,vector_charge d 2 u h0] at interp
  exact interp.trans (mul_le_mul' hz hg)

/-- The product energy is a genuine physical integral. Component
aggregation uses a deliberately nonsharp dimension-squared constant
to avoid introducing any separate vector-valued Fourier transform. -/
theorem vector_product (n : ℕ) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧
      ∀ w v : Field (periodic (n+2)),
        torusFourier (n+2) w 0=0 → torusFourier (n+2) v 0=0 →
        (∀ i, MemLp (fun x => coordinate (n+2) v i x) ∞ volume) →
        MemLp (fun x => ‖w x‖*‖v x‖) 2 (periodic (n+2)).μ ∧
        ENNReal.ofReal (∫ x, ‖w x‖^2*‖v x‖^2 ∂(periodic (n+2)).μ) ≤
          K*torusSq (n+2) 1 w*torusSq (n+2) (n+1) v := by
  obtain ⟨K,hK,H⟩ := periodic_scalar_product n
  let d := n+2
  refine ⟨(d:ℝ≥0∞)^2*K,by finiteness,?_⟩
  intro w v hw hv bounded
  have comp (i j : Fin d) :
      MemLp (fun x => coordinate d w i x*coordinate d v j x) 2 volume ∧
      ENNReal.ofReal (∫ x, ‖coordinate d w i x*coordinate d v j x‖^2) ≤
        K*torusSq d 1 w*torusSq d (n+1) v := by
    obtain ⟨hm,hb⟩ := H (coordinate d w i) (coordinate d v j)
      (by rw [coordinate_coeff,hw]; simp)
      (by rw [coordinate_coeff,hv]; simp) (bounded j)
    exact ⟨hm,hb.trans (mul_le_mul'
      (mul_le_mul_left (coordinate_charge_le d 1 w hw i) K)
      (coordinate_charge_le d (n+1) v hv j))⟩
  have pair_mem (i j : Fin d) :
      MemLp (fun x => ‖w x i*v x j‖) 2 (periodic d).μ := by
    apply (comp i j).1.norm.ae_eq
    filter_upwards [coordinate_ae d w i,coordinate_ae d v j] with x hx hy
    simp only [hx,hy,← Complex.ofReal_mul,Complex.norm_real]
  have pair_int (i j : Fin d) :
      Integrable (fun x => ‖w x i*v x j‖^2) (periodic d).μ := by
    simpa only [norm_norm] using (pair_mem i j).integrable_norm_pow (p:=2) (by decide)
  have eq (x : Torus d) :
      ‖w x‖^2*‖v x‖^2 = ∑ i : Fin d, ∑ j : Fin d, ‖w x i*v x j‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin d => ℝ),
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin d => ℝ),Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [norm_mul,mul_pow]
  have hi : Integrable (fun x => ‖w x‖^2*‖v x‖^2) (periodic d).μ := by
    apply (integrable_finsetSum Finset.univ (fun i _ =>
      integrable_finsetSum Finset.univ (fun j _ => pair_int i j))).congr
    exact .of_forall fun x => (eq x).symm
  have hm : MemLp (fun x => ‖w x‖*‖v x‖) 2 (periodic d).μ := by
    apply (integrable_norm_rpow_iff
      ((Lp.aestronglyMeasurable w).norm.mul (Lp.aestronglyMeasurable v).norm)
      (by norm_num : (2:ℝ≥0∞)≠0) (by norm_num : (2:ℝ≥0∞)≠⊤)).mp
    simpa only [ENNReal.toReal_ofNat,Real.rpow_natCast,
      Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),mul_pow]
      using hi
  refine ⟨hm,?_⟩
  have term (i j : Fin d) :
      ENNReal.ofReal (∫ x, ‖w x i*v x j‖^2 ∂(periodic d).μ) ≤
        K*torusSq d 1 w*torusSq d (n+1) v := by
    have e : (∫ x, ‖w x i*v x j‖^2 ∂(periodic d).μ) =
        ∫ x, ‖coordinate d w i x*coordinate d v j x‖^2 := by
      apply integral_congr_ae
      filter_upwards [coordinate_ae d w i,coordinate_ae d v j] with x hx hy
      simp only [hx,hy,← Complex.ofReal_mul,Complex.norm_real]
    rw [e]
    exact (comp i j).2
  calc
    _ = ENNReal.ofReal (∑ i : Fin d, ∑ j : Fin d,
        ∫ x, ‖w x i*v x j‖^2 ∂(periodic d).μ) := by
      simp_rw [eq]
      rw [integral_finsetSum Finset.univ (fun i _ =>
        integrable_finsetSum Finset.univ (fun j _ => pair_int i j))]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact integral_finsetSum Finset.univ (fun j _ => pair_int i j)
    _ = ∑ i : Fin d, ∑ j : Fin d,
        ENNReal.ofReal (∫ x, ‖w x i*v x j‖^2 ∂(periodic d).μ) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg
        (fun j _ => integral_nonneg (fun _ => sq_nonneg _)))]
      apply Finset.sum_congr rfl
      intro i _
      exact ENNReal.ofReal_sum_of_nonneg (fun j _ => integral_nonneg (fun _ => sq_nonneg _))
    _ ≤ ∑ _ : Fin d, ∑ _ : Fin d, K*torusSq d 1 w*torusSq d (n+1) v :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => term i j))
    _ = _ := by simp [d,pow_two,mul_assoc]

#check @half_charge
#check @vector_product
end
end AttackOnStokes.Bridges.O3PeriodicVectorProduct
