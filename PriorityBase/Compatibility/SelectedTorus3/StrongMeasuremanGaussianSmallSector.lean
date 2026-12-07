import StrongMeasuremanFixedLaw
import StrongMeasuremanGaussianSupport
import StrongMeasuremanActionContinuity
import MethbokeAddon.WeakFouriermanB.LocalGalerkinBounds

/-! A positive-mass sector where one explicit action bound works for every
physical spherical Galerkin cutoff at the original datum's QFB horizon. -/

namespace StrongMeasureman.TorusGaussian

open Set MeasureTheory Measureman SingularClosure
open MethbokeAddon.WeakFouriermanB MethbokeAddon.EhrenfestObstruction AttackOnStokes.XRegular
open scoped ENNReal Topology
set_option autoImplicit false

noncomputable section

local instance : MeasurableSpace (periodicSmoothData 3) := borel _
local instance : BorelSpace (periodicSmoothData 3) := ⟨rfl⟩

private theorem gradient_component (z : periodicSmoothData 3) (x : Vec) (i : Fin 3) :
    coordinateDerivative (periodicCodeDatum z).val i x =
      z.val.2.2 1 x (fun _ => unitVector i) := by
  have he : (periodicCodeDatum z).val = z.val.2.1 := (funext z.property.2.1).symm
  have hj := z.property.1.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := 1)
    (WithTop.coe_le_coe.mpr le_top) uniqueDiffOn_univ (Set.mem_univ x)
  rw [he, hj, iteratedFDerivWithin_univ, iteratedFDeriv_one_apply]
  rfl

/-- The physical enstrophy of the sampled datum is continuous in the
smooth topology, by integration of its first jet over the compact unit cube. -/
theorem continuous_codeDissipation :
    Continuous (fun z : periodicSmoothData 3 => physicalDissipation (periodicCodeDatum z).val) := by
  let G : C(periodicSmoothData 3 × ↥unitCube, ℝ) :=
    ⟨fun p => ∑ i : Fin 3, ∑ j : Fin 3,
      (p.1.val.2.2 1 p.2.val (fun _ => unitVector i) j) ^ 2, by
      apply continuous_finsetSum
      intro i _
      apply continuous_finsetSum
      intro j _
      fun_prop⟩
  let μ : Measure (↥unitCube) := Measure.comap Subtype.val volume
  let : CompactSpace (↥unitCube) := isCompact_iff_compactSpace.mp isCompact_unitCube
  let : IsFiniteMeasure μ := ⟨by
    change (Measure.comap ((↑) : ↥unitCube → Vec) (volume : Measure Vec)) Set.univ < ⊤
    rw [comap_subtype_coe_apply isCompact_unitCube.measurableSet, Set.image_univ,
      Subtype.range_coe]
    exact isCompact_unitCube.measure_lt_top⟩
  let L : C(↥unitCube, ℝ) →L[ℝ] ℝ := L1.integralCLM.comp (ContinuousMap.toLp 1 μ ℝ)
  refine (L.continuous.comp G.curry.continuous).congr fun z => ?_
  unfold physicalDissipation
  rw [← integral_subtype_comap isCompact_unitCube.measurableSet]
  change L1.integralCLM (ContinuousMap.toLp 1 μ ℝ (G.curry z)) = _
  rw [← L1.integral_eq, L1.integral_eq_integral]
  refine (integral_congr_ae (ContinuousMap.coeFn_toLp (p := 1) μ (G.curry z))).trans ?_
  apply integral_congr_ae
  filter_upwards with x
  simp only [gradientSquareDensity, gradient_component]
  rfl

/-- Initial enstrophy less than one and QFB waiting time shorter than
the common Galerkin existence interval for this enstrophy cap. -/
def smallSector (ν : ℝ) : Set (periodicSmoothData 3) :=
  {z | physicalDissipation (periodicCodeDatum z).val < 1 ∧
    torusQFBWindow ν (periodicCodeDatum z) < localGalerkinTime ν 1}

theorem isOpen_smallSector (ν : ℝ) : IsOpen (smallSector ν) :=
  (isOpen_lt continuous_codeDissipation continuous_const).inter
    (isOpen_lt (continuous_torusQFBWindow ν periodicCodeDatum continuous_periodicCodeDatum_joint)
      continuous_const)

private theorem window_zero (ν : ℝ) : torusQFBWindow ν (periodicCodeDatum 0) = 0 := by
  have hzero : (periodicCodeDatum 0).val = (fun _ => 0) := rfl
  rw [torusQFBWindow_eq, hzero, physicalEnergy_eq_integral_norm_sq]
  simp

theorem zero_mem_smallSector (ν : ℝ) (hν : 0 < ν) : 0 ∈ smallSector ν := by
  have hzero : (periodicCodeDatum 0).val = (fun _ => 0) := rfl
  constructor
  · simp [physicalDissipation, gradientSquareDensity, coordinateDerivative, hzero]
  · rw [window_zero]
    exact localGalerkinTime_pos hν zero_le_one

/-- This constant works for every member of the sector and every cutoff. -/
def smallSectorBudget (ν : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (16 / ν ^ 3) * ENNReal.ofReal (localGalerkinTime ν 1)

private theorem budget_le_window (ν : ℝ) (hν : 0 < ν)
    {z : periodicSmoothData 3} (hz : z ∈ smallSector ν) :
    (⨆ n, torusBudgetAction ν hν n (periodicCodeDatum z)) ≤
      ENNReal.ofReal (16 / ν ^ 3) * ENNReal.ofReal (torusQFBWindow ν (periodicCodeDatum z)) := by
  let a := periodicCodeDatum z
  let H := torusQFBWindow ν a
  apply iSup_le
  intro n
  calc
    torusBudgetAction ν hν n a ≤ ∫⁻ _ in Icc (0 : ℝ) H, ENNReal.ofReal (16 / ν ^ 3) := by
      apply setLIntegral_mono measurable_const
      intro t ht
      apply ENNReal.ofReal_le_ofReal
      apply div_le_div_of_nonneg_right _ (pow_nonneg hν.le _)
      have hd := (galerkin_uniform_local_enstrophy_accumulation ν 1 hν zero_le_one
        a.val a.property hz.1.le (n+1) (canonicalFamily ν hν a n) t
        ⟨ht.1, ht.2.trans hz.2.le⟩).1
      have hub : canonicalD ν hν a n t ≤ 4 := by norm_num [canonicalD] at hd ⊢; exact hd
      exact (pow_le_pow_left₀ (canonicalD_nonneg ν hν a n t) hub 2).trans_eq (by norm_num)
    _ = ENNReal.ofReal (16 / ν ^ 3) * ENNReal.ofReal H := by
      rw [setLIntegral_const, Real.volume_Icc, sub_zero]

theorem smallSector_uniform_budget (ν : ℝ) (hν : 0 < ν)
    {z : periodicSmoothData 3} (hz : z ∈ smallSector ν) :
    (⨆ n, torusBudgetAction ν hν n (periodicCodeDatum z)) ≤ smallSectorBudget ν :=
  (budget_le_window ν hν hz).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal hz.2.le) _)

theorem smallSectorBudget_lt_top (ν : ℝ) : smallSectorBudget ν < ⊤ :=
  ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- A fixed full-support law assigns positive mass to one explicitly
bounded section of the original physical cutoff actions. -/
theorem positive_uniform_budget (μ : Measure (periodicSmoothData 3)) [μ.IsOpenPosMeasure]
    (ν : ℝ) (hν : 0 < ν) :
    0 < μ {z | (⨆ n, torusBudgetAction ν hν n (periodicCodeDatum z)) ≤ smallSectorBudget ν} :=
  lt_of_lt_of_le ((isOpen_smallSector ν).measure_pos μ ⟨0, zero_mem_smallSector ν hν⟩)
    (measure_mono fun _ hz => smallSector_uniform_budget ν hν hz)

/-- For every positive budget, the one fixed physical Gaussian assigns
positive mass to globally regular smooth fields which meet that budget at
their own QFB waiting time, simultaneously for all spherical cutoffs. -/
theorem fieldLaw_regular_budget_pos (ν : ℝ) (hν : 0 < ν) (ε : ℝ) (hε : 0 < ε) :
    0 < fieldLaw {z | Regular3 ν (periodicCodeDatum z).val ∧
      (⨆ n, torusBudgetAction ν hν n (periodicCodeDatum z)) < ENNReal.ofReal ε} := by
  let G (z : periodicSmoothData 3) := (16 / ν ^ 3) * torusQFBWindow ν (periodicCodeDatum z)
  have hc : Continuous G :=
    continuous_const.mul (continuous_torusQFBWindow ν periodicCodeDatum continuous_periodicCodeDatum_joint)
  let U := smallSector ν ∩ {z | G z < ε}
  have hU : IsOpen U := (isOpen_smallSector ν).inter (isOpen_lt hc continuous_const)
  have hz : (0 : periodicSmoothData 3) ∈ U :=
    ⟨zero_mem_smallSector ν hν, by simpa [G, window_zero] using hε⟩
  have hp : 0 < fieldLaw U := fourierSpan_neighborhood_pos synthesis measurable_synthesis
    ae_hasSum_synthesis (Submodule.zero_mem _) (hU.mem_nhds hz)
  apply hp.trans_le (measure_mono ?_)
  intro z h
  have hb := budget_le_window ν hν h.1
  rw [← ENNReal.ofReal_mul (by positivity)] at hb
  have hu : (⨆ n, torusBudgetAction ν hν n (periodicCodeDatum z)) < ENNReal.ofReal ε :=
    hb.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr h.2)
  exact ⟨(T3_REGULAR_IFF_QFB_SUP_ACTION_LT_TOP ν hν (periodicCodeDatum z)).mpr
    (hu.trans ENNReal.ofReal_lt_top), hu⟩

#print axioms positive_uniform_budget
#print axioms fieldLaw_regular_budget_pos

end
end StrongMeasureman.TorusGaussian
