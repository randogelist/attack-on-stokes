import FRONTIER_PRIME.Euler.MixedIdealBasis

/-! The mixed embedding has inverse covolume as its volume multiplier.
The sup norm on the mixed space requires only additive Haar measure. -/
namespace FrontierPrime.Expanded.IdealOrbit
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open MeasureTheory
open scoped Classical nonZeroDivisors
set_option autoImplicit false
noncomputable section

private theorem basis_volume_map {E ι : Type} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (b : Module.Basis ι ℝ E) :
    Measure.map b.equivFun.symm.toContinuousLinearEquiv volume = b.addHaar := by
  rw [← addHaarMeasure_eq_volume_pi ι, ← Module.Basis.parallelepiped_basisFun,
    ← Module.Basis.addHaar_def, Module.Basis.map_addHaar]
  apply congrArg Module.Basis.addHaar
  refine DFunLike.ext _ _ fun i => ?_
  change b.equivFun.symm (Pi.basisFun ℝ ι i) = b i
  apply b.equivFun.injective
  rw [b.equivFun.apply_symm_apply]
  funext j
  rw [Module.Basis.equivFun_self]
  simp [Pi.single_apply, eq_comm]

private theorem basis_covolume {E ι : Type} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis ι ℝ E) (hL : Submodule.span ℤ (Set.range b) = L) :
    b.addHaar = ENNReal.ofReal ((ZLattice.covolume L μ)⁻¹) • μ := by
  have hD := ZSpan.isAddFundamentalDomain b μ
  rw [hL] at hD
  have hv : ENNReal.ofReal (ZLattice.covolume L μ) = μ b.parallelepiped := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L μ hD, measureReal_def,
      ENNReal.ofReal_toReal (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne,
      Module.Basis.coe_parallelepiped]
    exact measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped b μ)
  have he : μ = ENNReal.ofReal (ZLattice.covolume L μ) • b.addHaar := by
    rw [hv, Module.Basis.addHaar_def]
    exact Measure.addHaarMeasure_unique μ b.parallelepiped
  have hp := ZLattice.covolume_pos L μ
  rw [ENNReal.ofReal_inv_of_pos hp]
  refine Eq.trans ?_ (congrArg (fun ν : Measure E =>
    (ENNReal.ofReal (ZLattice.covolume L μ))⁻¹ • ν) he.symm)
  rw [smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top, one_smul]

variable (K : Type) [Field K] [NumberField K] (C : ClassGroup (𝓞 K))

theorem classLattice_covolume :
    ZLattice.covolume (classLattice K C) =
      (Ideal.absNorm (inverseClassRep K C).val : ℝ) *
        (2⁻¹) ^ nrComplexPlaces K * Real.sqrt |NumberField.discr K| := by
  rw [classLattice, covolume_idealLattice, FractionalIdeal.coe_mk0,
    FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast]

theorem idealEmbedding_map_volume :
    Measure.map (idealEmbedding K C) volume =
      ENNReal.ofReal (((Ideal.absNorm (inverseClassRep K C).val : ℝ) *
        (2⁻¹) ^ nrComplexPlaces K * Real.sqrt |NumberField.discr K|)⁻¹) •
        (volume : Measure (mixedSpace K)) := by
  haveI : Measure.IsAddHaarMeasure (volume : Measure (mixedSpace K)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  rw [← classLattice_covolume K C, idealEmbedding, basis_volume_map]
  exact basis_covolume volume (classLattice K C) (idealRealBasis K C) (idealRealBasis_span K C)

end
end FrontierPrime.Expanded.IdealOrbit
