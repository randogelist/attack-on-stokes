import Spine.Bridges.O5_PeriodicGradientSynthesis
import Spine.Bridges.O5_LatticeSpectralVolume
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! # O5 native periodic low/high Fourier splitting

Use the existing scalar Hilbert Fourier basis in the original product
Haar measure. A finite sum of basis functions is the low part; its
complement is the original scalar L² component minus that sum.
Assembling the components gives actual complex vector L² fields.
The low polynomial has the pointwise Fourier L¹ bound, and Parseval
gives the exact complementary vector L² energy.

The mean-zero assumption is used only to remove the omitted zero
frequency from the complementary energy. No pointwise convergence
of a full Fourier series, or smoothness of the input, is assumed.

Source preparation; native compilation of this module and its
dependencies is outstanding.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.DimensionalGGHMMSM.O5

open MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace BigOperators
open D3_QFB.EnergyPath WeakQFDimensional

noncomputable section

abbrev TorusComplexEnergy (d : ℕ) := Lp (CVec d) 2 (periodic d).μ

private theorem splitScalar_repr (d : ℕ) (u : TorusScalarEnergy d)
    (k : TorusMode d) :
    (UnitAddTorus.mFourierBasis (d:=Fin d)).repr u k =
      periodicScalarCoeff d u k := by
  simpa only [periodicScalarCoeff,UnitAddTorus.mFourierCoeff,smul_eq_mul] using
    UnitAddTorus.mFourierBasis_repr u k

def periodicScalarLow (d : ℕ) (u : TorusScalarEnergy d) (s : Finset (TorusMode d)) :
    TorusScalarEnergy d :=
  ∑ k ∈ s, periodicScalarCoeff d u k • UnitAddTorus.mFourierLp 2 k

theorem periodicScalarLow_coeff (d : ℕ) (u : TorusScalarEnergy d)
    (s : Finset (TorusMode d)) (k : TorusMode d) :
    periodicScalarCoeff d (periodicScalarLow d u s) k =
      if k ∈ s then periodicScalarCoeff d u k else 0 := by
  classical
  let B := UnitAddTorus.mFourierBasis (d:=Fin d)
  rw [← splitScalar_repr]
  unfold periodicScalarLow
  change B.repr (∑ l ∈ s,periodicScalarCoeff d u l • UnitAddTorus.mFourierLp 2 l) k = _
  rw [map_sum]
  simp only [map_smul,← UnitAddTorus.coe_mFourierBasis,HilbertBasis.repr_self,
    lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply]
  by_cases hk : k ∈ s
  · rw [if_pos hk,Finset.sum_eq_single k]
    · simp
    · intro l _ hl
      rw [lp.single_apply_ne _ _ _ hl.symm,smul_zero]
    · exact fun h => (h hk).elim
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro l hl
    have hne : k ≠ l := fun he => hk (he.symm ▸ hl)
    rw [lp.single_apply_ne _ _ _ hne,smul_zero]

theorem periodicScalarLow_ae (d : ℕ) (u : TorusScalarEnergy d)
    (s : Finset (TorusMode d)) :
    ∀ᵐ x ∂(periodic d).μ,
      periodicScalarLow d u s x =
        ∑ k ∈ s, periodicScalarCoeff d u k * UnitAddTorus.mFourier k x := by
  let f (k : TorusMode d) : TorusScalarEnergy d :=
    periodicScalarCoeff d u k • UnitAddTorus.mFourierLp 2 k
  have H (k : TorusMode d) :
      ∀ᵐ x ∂(periodic d).μ,
        f k x = periodicScalarCoeff d u k * UnitAddTorus.mFourier k x := by
    filter_upwards [Lp.coeFn_smul (periodicScalarCoeff d u k)
      (UnitAddTorus.mFourierLp 2 k),UnitAddTorus.coeFn_mFourierLp 2 k] with x hx hy
    change f k x = _ at hx
    rw [hx,Pi.smul_apply,hy,smul_eq_mul]
  filter_upwards [Lp.coeFn_finsetSum s f,ae_all_iff.mpr H] with x hx hy
  change (∑ k ∈ s,f k) x = _
  rw [hx]
  simp only [Finset.sum_apply,hy]

def periodicScalarHigh (d : ℕ) (u : TorusScalarEnergy d) (s : Finset (TorusMode d)) :
    TorusScalarEnergy d :=
  u-periodicScalarLow d u s

theorem periodicScalarHigh_coeff (d : ℕ) (u : TorusScalarEnergy d)
    (s : Finset (TorusMode d)) (k : TorusMode d) :
    periodicScalarCoeff d (periodicScalarHigh d u s) k =
      if k ∈ s then 0 else periodicScalarCoeff d u k := by
  classical
  unfold periodicScalarHigh
  rw [← splitScalar_repr,map_sub,lp.coeFn_sub,Pi.sub_apply,
    splitScalar_repr,splitScalar_repr,periodicScalarLow_coeff]
  split_ifs <;> simp

/-- Scalar Parseval with the squared-energy integral kept in ENNReal. -/
theorem periodicScalar_energy (d : ℕ) (u : TorusScalarEnergy d) :
    (∫⁻ x,ENNReal.ofReal (‖u x‖^2) ∂(periodic d).μ) =
      ∑' k : TorusMode d,ENNReal.ofReal (‖periodicScalarCoeff d u k‖^2) := by
  have H := UnitAddTorus.hasSum_sq_mFourierCoeff u
  change HasSum (fun k : TorusMode d => ‖periodicScalarCoeff d u k‖^2)
    (∫ x,‖u x‖^2 ∂(periodic d).μ) at H
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) H.summable,H.tsum_eq]
  exact (ofReal_integral_eq_lintegral_ofReal
    u.memLp.norm.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)).symm

private def complexCoordinateInjection (d : ℕ) (i : Fin d) : ℂ →L[ℂ] CVec d :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single i 1)

/-- Assemble scalar Hilbert components in the original finite-dimensional
complex velocity norm. -/
def assembleTorusComponents (d : ℕ) (v : Fin d → TorusScalarEnergy d) :
    TorusComplexEnergy d :=
  ∑ i : Fin d,(complexCoordinateInjection d i).compLp (v i)

theorem assembleTorusComponents_ae (d : ℕ) (v : Fin d → TorusScalarEnergy d) :
    ∀ᵐ x ∂(periodic d).μ,∀ i,assembleTorusComponents d v x i = v i x := by
  let f (j : Fin d) := (complexCoordinateInjection d j).compLp (v j)
  have H (j : Fin d) : ∀ᵐ x ∂(periodic d).μ,
      f j x = v j x • EuclideanSpace.single j (1:ℂ) :=
    (complexCoordinateInjection d j).coeFn_compLp (v j)
  filter_upwards [Lp.coeFn_finsetSum Finset.univ f,ae_all_iff.mpr H] with x hx hy
  intro i
  change (∑ j : Fin d,f j) x i = _
  rw [hx]
  simp only [Finset.sum_apply]
  change (∑ j : Fin d,(f j x) i) = _
  simp [hy,EuclideanSpace.single_apply,PiLp.smul_apply]

theorem assembleTorusComponents_energy (d : ℕ) (v : Fin d → TorusScalarEnergy d) :
    ENNReal.ofReal (‖assembleTorusComponents d v‖^2) =
      ∑ i : Fin d,∑' k : TorusMode d,ENNReal.ofReal (‖periodicScalarCoeff d (v i) k‖^2) := by
  rw [← lp2_sq_lintegral (periodic d).μ (assembleTorusComponents d v)]
  have he : (∫⁻ x,ENNReal.ofReal (‖assembleTorusComponents d v x‖^2)
        ∂(periodic d).μ) =
      ∫⁻ x,∑ i : Fin d,ENNReal.ofReal (‖v i x‖^2) ∂(periodic d).μ := by
    apply lintegral_congr_ae
    filter_upwards [assembleTorusComponents_ae d v] with x hx
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin d => ℂ),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    simp_rw [hx]
  rw [he,lintegral_finsetSum' _ (fun i _ =>
    ((v i).aestronglyMeasurable.norm.aemeasurable.pow_const 2).ennreal_ofReal)]
  simp_rw [periodicScalar_energy]

private theorem splitComponent_ae (d : ℕ) (u : Field (periodic d)) (i : Fin d) :
    ∀ᵐ x ∂(periodic d).μ,periodicComponent d u i x = (u x i : ℂ) :=
  (Complex.ofRealCLM.comp (EuclideanSpace.proj i : Vec d →L[ℝ] ℝ)).coeFn_compLp u

/-- Exact vector finite-mode splitting, for an arbitrary finite set of
frequencies. This is stronger than just a scalar component bound. -/
theorem periodicFiniteFourierSplit (d : ℕ) (u : Field (periodic d))
    (s : Finset (TorusMode d)) :
    ∃ lo hi : TorusComplexEnergy d,
      lo+hi = (complexify d).compLp u ∧
      (∀ᵐ x ∂(periodic d).μ,‖lo x‖ ≤ ∑ k ∈ s,‖torusFourier d u k‖) ∧
      ENNReal.ofReal (‖hi‖^2) =
        ∑' k : TorusMode d,if k ∈ s then 0 else ENNReal.ofReal (‖torusFourier d u k‖^2) := by
  classical
  let v (i : Fin d) := periodicComponent d u i
  let l (i : Fin d) := periodicScalarLow d (v i) s
  let h (i : Fin d) := periodicScalarHigh d (v i) s
  let lo := assembleTorusComponents d l
  let hi := assembleTorusComponents d h
  refine ⟨lo,hi,?_,?_,?_⟩
  · apply Lp.ext
    have hsub (i : Fin d) : ∀ᵐ x ∂(periodic d).μ,h i x = v i x-l i x :=
      Lp.coeFn_sub (v i) (l i)
    filter_upwards [Lp.coeFn_add lo hi,(complexify d).coeFn_compLp u,
      assembleTorusComponents_ae d l,assembleTorusComponents_ae d h,
      ae_all_iff.mpr hsub,ae_all_iff.mpr (splitComponent_ae d u)]
      with x hsum hcx hlo hhi hh hv
    rw [hsum,hcx]
    apply PiLp.ext
    intro i
    change lo x i+hi x i = complexify d (u x) i
    rw [hlo i,hhi i,hh i,complexify_coordinate,← hv i]
    ring
  · have H (i : Fin d) : ∀ᵐ x ∂(periodic d).μ,
        l i x = ∑ k ∈ s,torusFourier d u k i * UnitAddTorus.mFourier k x := by
      simpa only [l,v,periodicComponent_coeff] using periodicScalarLow_ae d (v i) s
    filter_upwards [assembleTorusComponents_ae d l,ae_all_iff.mpr H] with x hx hy
    have he : lo x = ∑ k ∈ s,UnitAddTorus.mFourier k x • torusFourier d u k := by
      apply PiLp.ext
      intro i
      rw [hx i,hy i]
      simp only [PiLp.smul_apply,smul_eq_mul]
      simp_rw [mul_comm (UnitAddTorus.mFourier _ x) _]
    rw [he]
    calc
      _ ≤ ∑ k ∈ s,‖UnitAddTorus.mFourier k x • torusFourier d u k‖ :=
        norm_sum_le _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro k _
        rw [norm_smul]
        have hK := (UnitAddTorus.mFourier k).norm_coe_le_norm x
        rw [UnitAddTorus.mFourier_norm] at hK
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hK (norm_nonneg (torusFourier d u k))
  · change ENNReal.ofReal (‖assembleTorusComponents d h‖^2) = _
    rw [assembleTorusComponents_energy]
    simp_rw [h,periodicScalarHigh_coeff,v,periodicComponent_coeff]
    calc
      _ = ∑' k : TorusMode d,∑ i : Fin d,
          ENNReal.ofReal (‖if k ∈ s then 0 else torusFourier d u k i‖^2) := by
        simpa only [tsum_fintype] using
          (ENNReal.tsum_comm (f:=fun (i : Fin d) (k : TorusMode d) =>
            ENNReal.ofReal (‖if k ∈ s then 0 else torusFourier d u k i‖^2)))
      _ = _ := by
        apply tsum_congr
        intro k
        by_cases hk : k ∈ s
        · simp [hk]
        · simp only [if_neg hk,PiLp.norm_sq_eq_of_L2 (fun _ : Fin d => ℂ),
            ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]

/-- Use precisely the native nonzero low frequencies, with the
original mean-zero Fourier condition. The complement then contains
only the actual high frequencies in the energy equality. -/
theorem GGH_PERIODIC_FOURIER_SPLIT (d : ℕ) (u : Field (periodic d))
    (hmean : torusFourier d u 0 = 0) {R : ℝ} (hR : 0 < R) :
    ∃ lo hi : TorusComplexEnergy d,
      lo+hi = (complexify d).compLp u ∧
      (∀ᵐ x ∂(periodic d).μ,‖lo x‖ ≤
        ∑ k ∈ (lattice_lowFrequency_finite d R hR).toFinset,‖torusFourier d u k‖) ∧
      ENNReal.ofReal (‖hi‖^2) =
        ∫⁻ k in {k : TorusMode d | R < latticeRadius d k},
          ENNReal.ofReal (‖torusFourier d u k‖^2) ∂Measure.count := by
  classical
  let s := (lattice_lowFrequency_finite d R hR).toFinset
  obtain ⟨lo,hi,hsum,hlo,hhi⟩ := periodicFiniteFourierSplit d u s
  refine ⟨lo,hi,hsum,hlo,?_⟩
  have hset : MeasurableSet {k : TorusMode d | R < latticeRadius d k} :=
    measurableSet_lt measurable_const (latticeRadius_measurable d)
  rw [hhi,← lintegral_indicator hset,lintegral_count]
  apply tsum_congr
  intro k
  by_cases hk : k = 0
  · subst k
    simp [hmean,latticeRadius_zero]
  have hpos : 0 < latticeRadius d k :=
    (show 0 < 2*Real.pi by positivity).trans_le (latticeRadius_ge_nonzero d k hk)
  by_cases h : latticeRadius d k ≤ R
  · have hs : k ∈ s := Set.Finite.mem_toFinset.mpr ⟨hpos,h⟩
    simp [hs,show ¬ R < latticeRadius d k from not_lt_of_ge h]
  · have hs : k ∉ s := fun H => h (Set.Finite.mem_toFinset.mp H).2
    simp [hs,lt_of_not_ge h]

#check @periodicScalarLow_coeff
#check @periodicScalar_energy
#check @periodicFiniteFourierSplit
#check @GGH_PERIODIC_FOURIER_SPLIT

end
end AttackOnStokes.Bridges.DimensionalGGHMMSM.O5
