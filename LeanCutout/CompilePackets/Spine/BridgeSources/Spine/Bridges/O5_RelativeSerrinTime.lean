import Spine.Bridges.O5_ConvectionMeasurability

/-! # O5 time-integrated physical relative convection

The spatial Sobolev estimates give an integrable scalar triple at
almost every time. The clipped L² pairings then establish AE
measurability of the actual relative convection rate. Young
absorption bounds its absolute value by the integrable gradient
energy and finite midpoint action times bounded kinetic energy.

The final receiving theorem uses the actual physical cross balance.
There is no separately postulated rate or spatial Serrin inequality.
Native mean-zero and relative-gradient calibration remain explicit
at this interface, as do the time measurability of the velocity
and gradient maps. The cross balance itself is not derived here.
Source candidate only; native verification is outstanding.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.DimensionalGGHMMSM.O5

open MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace BigOperators Interval
open D3_QFB.EnergyPath WeakQFDimensional

noncomputable section

def relativeComponent (d : ℕ) (Ω : Domain) (i : Fin d)
    (u : Field (model d Ω)) : ScalarEnergy (model d Ω).μ :=
  (EuclideanSpace.proj i : Vec d →L[ℝ] ℝ).compLp u

theorem relativeComponent_ae (d : ℕ) (Ω : Domain) (i : Fin d)
    (u : Field (model d Ω)) :
    ∀ᵐ x ∂(model d Ω).μ,relativeComponent d Ω i u x = u x i :=
  (EuclideanSpace.proj i : Vec d →L[ℝ] ℝ).coeFn_compLp u

theorem relativeComponent_continuous (d : ℕ) (Ω : Domain) (i : Fin d) :
    Continuous (relativeComponent d Ω i) :=
  ((EuclideanSpace.proj i : Vec d →L[ℝ] ℝ).compLpL 2 (model d Ω).μ).continuous

theorem relativeComponent_memLp (d : ℕ) (Ω : Domain) (i : Fin d)
    (u : Field (model d Ω)) {p : ℝ≥0∞}
    (hu : MemLp (fun x => u x) p (model d Ω).μ) :
    MemLp (fun x => relativeComponent d Ω i u x) p (model d Ω).μ :=
  ((EuclideanSpace.proj i : Vec d →L[ℝ] ℝ).comp_memLp' hu).ae_eq
    (relativeComponent_ae d Ω i u).symm

section Spatial

variable (d : ℕ) (hd : 2 ≤ d) (Ω : Domain)

local instance : ENNReal.HolderTriple (serrinP d) (serrinQ d) 2 :=
  serrin_holderTriple d hd

local instance : ENNReal.HolderTriple 2 2 1 := by
  constructor
  norm_num

/-- Each physical coordinate triple has an absolutely integrable
majorant on the original spatial measure. -/
theorem relativeComponentTriple_integrable
    (u w : Field (model d Ω)) (g : NativeGradientHilbert d Ω)
    (hu : MemLp (fun x => u x) (serrinP d) (model d Ω).μ)
    (hw : MemLp (fun x => w x) (serrinQ d) (model d Ω).μ)
    (i j : Fin d) :
    Integrable (fun x =>
      |relativeComponent d Ω i u x|*|relativeComponent d Ω j w x|*
        |relativeComponent d Ω i (g j) x|) (model d Ω).μ := by
  have hf := (relativeComponent_memLp d Ω i u hu).norm
  have hh := (relativeComponent_memLp d Ω j w hw).norm
  have hk := (relativeComponent d Ω i (g j)).memLp.norm
  have hprod : MemLp (fun x => ‖relativeComponent d Ω i u x‖*
      ‖relativeComponent d Ω j w x‖) 2 (model d Ω).μ :=
    hh.mul' hf
  simpa only [Real.norm_eq_abs] using
    (memLp_one_iff_integrable.mp (hk.mul' hprod))

/-- The finite coordinate expansion is equal to the original
relative convection integral, with no change of representatives
except through explicit AE equalities. -/
theorem relativeConvection_eq_component_sum
    (u w : Field (model d Ω)) (g : NativeGradientHilbert d Ω)
    (hu : MemLp (fun x => u x) (serrinP d) (model d Ω).μ)
    (hw : MemLp (fun x => w x) (serrinQ d) (model d Ω).μ) :
    relativeConvection d Ω u w g =
      ∑ j : Fin d,∑ i : Fin d,∫ x,
        relativeComponent d Ω i u x*relativeComponent d Ω j w x*
          relativeComponent d Ω i (g j) x ∂(model d Ω).μ := by
  let μ := (model d Ω).μ
  let f (j i : Fin d) (x : Carrier d Ω) :=
    relativeComponent d Ω i u x*relativeComponent d Ω j w x*
      relativeComponent d Ω i (g j) x
  have hf (j i : Fin d) : Integrable (f j i) μ := by
    apply (relativeComponentTriple_integrable d hd Ω u w g hu hw i j).mono'
    · unfold f
      exact (((relativeComponent d Ω i u).aestronglyMeasurable.mul
        (relativeComponent d Ω j w).aestronglyMeasurable).mul
          (relativeComponent d Ω i (g j)).aestronglyMeasurable)
    · exact Eventually.of_forall fun x => by simp [f,Real.norm_eq_abs,abs_mul]
  have hG : ∀ᵐ x ∂μ,∀ j i : Fin d,
      relativeComponent d Ω i (g j) x = g j x i :=
    ae_all_iff.mpr (fun j => ae_all_iff.mpr (fun i =>
      relativeComponent_ae d Ω i (g j)))
  unfold relativeConvection
  calc
    _ = ∫ x,∑ j : Fin d,∑ i : Fin d,f j i x ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr (fun i => relativeComponent_ae d Ω i u),
        ae_all_iff.mpr (fun i => relativeComponent_ae d Ω i w),hG]
        with x hU hW hg
      unfold relativeConvectionDensity
      apply Finset.sum_congr rfl
      intro j _
      rw [PiLp.inner_apply,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [f,hU i,hW j,hg j i,Real.inner_apply]
      ring
    _ = _ := by
      rw [integral_finsetSum _ (fun j _ =>
        integrable_finsetSum _ (fun i _ => hf j i))]
      apply Finset.sum_congr rfl
      intro j _
      exact integral_finsetSum _ (fun i _ => hf j i)

end Spatial

section Time

variable (d : ℕ) (hd : 2 ≤ d) (Ω : Domain)
variable [MeasurableSpace (Field (model d Ω))]
    [BorelSpace (Field (model d Ω))]
    [SecondCountableTopology (Field (model d Ω))]
    [MeasurableSpace (NativeGradientHilbert d Ω)]
    [BorelSpace (NativeGradientHilbert d Ω)]
    [SecondCountableTopology (NativeGradientHilbert d Ω)]
    [MeasurableSpace (ScalarEnergy (model d Ω).μ)]
    [BorelSpace (ScalarEnergy (model d Ω).μ)]
    [SecondCountableTopology (ScalarEnergy (model d Ω).μ)]

private theorem finiteSum_aemeasurable {I J : Type*} [MeasurableSpace I]
    (τ : Measure I) (s : Finset J) (f : J → I → ℝ)
    (h : ∀ j ∈ s,AEMeasurable (f j) τ) :
    AEMeasurable (fun t => ∑ j ∈ s,f j t) τ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (aemeasurable_const : AEMeasurable (fun _ : I => (0:ℝ)) τ)
  | @insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add
      (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

/-- The actual convection rate is AE measurable under its physical
spatial MemLp hypotheses. These need hold only almost everywhere
in time, not at every endpoint of the window. -/
theorem relativeConvection_aemeasurable {I : Type*} [MeasurableSpace I]
    (τ : Measure I) (U W : I → Field (model d Ω))
    (G : I → NativeGradientHilbert d Ω)
    (hU : AEMeasurable U τ) (hW : AEMeasurable W τ) (hG : AEMeasurable G τ)
    (hmem : ∀ᵐ t ∂τ,MemLp (fun x => U t x) (serrinP d) (model d Ω).μ ∧
      MemLp (fun x => W t x) (serrinQ d) (model d Ω).μ) :
    AEMeasurable (fun t => relativeConvection d Ω (U t) (W t) (G t)) τ := by
  let μ := (model d Ω).μ
  let f (j i : Fin d) (t : I) := ∫ x,
    relativeComponent d Ω i (U t) x*relativeComponent d Ω j (W t) x*
      relativeComponent d Ω i (G t j) x ∂μ
  have hm (j i : Fin d) : AEMeasurable (f j i) τ := by
    exact physicalScalarTriple_aemeasurable μ τ
      (fun t => relativeComponent d Ω i (U t))
      (fun t => relativeComponent d Ω j (W t))
      (fun t => relativeComponent d Ω i (G t j))
      ((relativeComponent_continuous d Ω i).measurable.comp_aemeasurable hU)
      ((relativeComponent_continuous d Ω j).measurable.comp_aemeasurable hW)
      (((relativeComponent_continuous d Ω i).comp
        (PiLp.continuous_apply j)).measurable.comp_aemeasurable hG)
      (hmem.mono fun t ht =>
        relativeComponentTriple_integrable d hd Ω (U t) (W t) (G t) ht.1 ht.2 i j)
  have hs : AEMeasurable (fun t => ∑ j : Fin d,∑ i : Fin d,f j i t) τ :=
    finiteSum_aemeasurable τ Finset.univ _ (fun j _ =>
      finiteSum_aemeasurable τ Finset.univ _ (fun i _ => hm j i))
  exact hs.congr (hmem.mono fun t ht =>
    (relativeConvection_eq_component_sum d hd Ω (U t) (W t) (G t) ht.1 ht.2).symm)

/-- Time integrability of the actual physical rate. It needs no
mixed-norm representative selection: the norm bound follows from
Young's inequality and the given scalar energy/action integrals. -/
theorem GGH_RELATIVE_CONVECTION_TIME_INTEGRABLE
    {I : Type*} [MeasurableSpace I] (τ : Measure I)
    (U W : I → Field (model d Ω)) (G : I → NativeGradientHilbert d Ω)
    (hU : AEMeasurable U τ) (hW : AEMeasurable W τ) (hG : AEMeasurable G τ)
    {ν B : ℝ} (hν : 0 < ν)
    (hcal : ∀ᵐ t ∂τ,sobolevZeroMode d Ω (U t) ∧ sobolevZeroMode d Ω (W t) ∧
      midpoint d Ω (U t) < ⊤ ∧
      weakGradient (model d Ω) (fun x => W t x) (fun j x => G t j x))
    (hiM : Integrable (fun t => (midpoint d Ω (U t)).toReal^2) τ)
    (hiG : Integrable (fun t => ‖G t‖^2) τ)
    (hB : ∀ᵐ t ∂τ,‖W t‖^2 ≤ B) :
    ∃ K : ℝ,0 < K ∧
      Integrable (fun t => relativeConvection d Ω (U t) (W t) (G t)) τ ∧
      ∀ᵐ t ∂τ,2*relativeConvection d Ω (U t) (W t) (G t) ≤
        2*K*Real.sqrt (midpoint d Ω (U t)).toReal*‖G t‖*
          Real.sqrt (‖W t‖*‖G t‖) := by
  obtain ⟨C₁,C₂,hC₁,hC₂,embedMid,embedHalf⟩ := GGH_DIMENSIONAL_SERRIN_LP d hd Ω
  have hmem : ∀ᵐ t ∂τ,MemLp (fun x => U t x) (serrinP d) (model d Ω).μ ∧
      MemLp (fun x => W t x) (serrinQ d) (model d Ω).μ := by
    filter_upwards [hcal] with t ht
    have hE := nativeSobolevCharge_two_of_weakGradient d Ω (W t) (G t) ht.2.2.2
    exact ⟨(embedMid (U t) ht.1 ht.2.2.1).1,
      (embedHalf (W t) ht.2.1 (by rw [hE]; exact ENNReal.ofReal_lt_top)).1⟩
  let N (t : I) := relativeConvection d Ω (U t) (W t) (G t)
  have hN : AEMeasurable N τ :=
    relativeConvection_aemeasurable d hd Ω τ U W G hU hW hG hmem
  obtain ⟨K,hK,hs⟩ := GGH_DIMENSIONAL_PHYSICAL_SERRIN d hd Ω
  have hsp : ∀ᵐ t ∂τ,|N t| ≤ K*Real.sqrt (midpoint d Ω (U t)).toReal*
      ‖G t‖*Real.sqrt (‖W t‖*‖G t‖) :=
    hcal.mono fun t ht => (hs (U t) (W t) (G t)
      ht.1 ht.2.1 ht.2.2.1 ht.2.2.2).2
  have hME : Integrable (fun t => (midpoint d Ω (U t)).toReal^2*‖W t‖^2) τ := by
    apply hiM.mul_bdd (hW.norm.pow_const 2).aestronglyMeasurable
    filter_upwards [hB] with t ht
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖W t‖)] using ht
  have hmajor := ((hiG.const_mul ν).add
    (hME.const_mul (2*K^4/ν^3))).const_mul (1/2:ℝ)
  refine ⟨K,hK,hmajor.mono' hN.aestronglyMeasurable ?_,?_⟩
  · filter_upwards [hsp] with t ht
    have H := serrin_young_absorb hν hK.le
      (Real.sqrt_nonneg (midpoint d Ω (U t)).toReal) (norm_nonneg (G t))
      (norm_nonneg (W t))
    have hsq : (Real.sqrt (midpoint d Ω (U t)).toReal)^4 =
        (midpoint d Ω (U t)).toReal^2 := by
      calc
        _ = ((Real.sqrt (midpoint d Ω (U t)).toReal)^2)^2 := by ring
        _ = _ := by rw [Real.sq_sqrt ENNReal.toReal_nonneg]
    rw [hsq] at H
    change ‖N t‖ ≤ (1/2:ℝ)*(ν*‖G t‖^2+
      (2*K^4/ν^3)*((midpoint d Ω (U t)).toReal^2*‖W t‖^2))
    rw [Real.norm_eq_abs]
    nlinarith only [ht,H]
  · filter_upwards [hsp] with t ht
    have H := (le_abs_self (N t)).trans ht
    change 2*N t ≤ _
    linarith only [H]

end Time

section NativeComparison

variable (d : ℕ) (hd : 2 ≤ d) (Ω : Domain)
variable [MeasurableSpace (Field (model d Ω))]
    [BorelSpace (Field (model d Ω))]
    [SecondCountableTopology (Field (model d Ω))]
    [MeasurableSpace (NativeGradientHilbert d Ω)]
    [BorelSpace (NativeGradientHilbert d Ω)]
    [SecondCountableTopology (NativeGradientHilbert d Ω)]
    [MeasurableSpace (ScalarEnergy (model d Ω).μ)]
    [BorelSpace (ScalarEnergy (model d Ω).μ)]
    [SecondCountableTopology (ScalarEnergy (model d Ω).μ)]

/-- Finite original midpoint action gives the integral of the
square of the finite real-valued midpoint charge. -/
theorem graph_midpointSq_integrable {ν : ℝ} (hν : 0 < ν) {n : ℕ}
    (u : PrefixPath (model d Ω) n)
    (hfin : pathCost (model d Ω) (midpoint d Ω) ν u < ⊤) :
    IntegrableOn (fun t => (midpoint d Ω (extendPath (model d Ω) u t)).toReal^2)
      (Icc 0 (horizon n)) := by
  have H := serrinCoefficient_integrable (model d Ω) (midpoint d Ω)
    (dimensional_charges_measurable d Ω).2 (ν^3) ν u hfin
  apply H.congr
  exact Eventually.of_forall fun t => by
    unfold serrinCoefficient
    rw [ENNReal.toReal_div,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (show 0 ≤ ν^3 by positivity)]
    field_simp [ne_of_gt hν]

/-- Comparison from the actual physical cross balance. The former
free scalar rate N, its time integrability and the spatial Serrin
inequality are derived. Native mean and relative weak-gradient
identification remain explicit, so this is not yet a full
PrefixCalibration proof. -/
theorem GGH_DIMENSIONAL_PREFIX_COMPARE_OF_PHYSICAL_CROSS_BALANCE
    {S : Type*} (datum : S → Field (model d Ω))
    {ν : ℝ} (hν : 0 < ν) {a : S} {n : ℕ}
    (p : LHPath (model d Ω) ν (datum a)) (u : PrefixPath (model d Ω) n)
    (hu : (a,u) ∈ finitePrefixGraph (model d Ω) (midpoint d Ω) ν n
      (physicalPrefixGraph (model d Ω) datum ν n (gradientSq d Ω)))
    (hmap : Measurable (nativeGradientMap d Ω))
    (hvel : AEMeasurable p.1 (volume.restrict (Icc 0 (horizon n))))
    (hcal : ∀ᵐ t ∂volume.restrict (Icc 0 (horizon n)),
      sobolevZeroMode d Ω (extendPath (model d Ω) u t) ∧
      sobolevZeroMode d Ω (extendPath (model d Ω) u t-p.1 t) ∧
      midpoint d Ω (extendPath (model d Ω) u t) < ⊤ ∧
      weakGradient (model d Ω)
        (fun x => (extendPath (model d Ω) u t-p.1 t) x)
        (fun j x => (nativeGradientMap d Ω (extendPath (model d Ω) u t)-
          nativeGradientMap d Ω (p.1 t)) j x))
    (hcross : ∀ t ∈ Icc 0 (horizon n),
      ⟪extendPath (model d Ω) u t,p.1 t⟫_ℝ-
        ⟪extendPath (model d Ω) u 0,p.1 0⟫_ℝ =
      -2*ν*(∫ r in (0:ℝ)..t,
        ⟪nativeGradientMap d Ω (extendPath (model d Ω) u r),
          nativeGradientMap d Ω (p.1 r)⟫_ℝ)-
        ∫ r in (0:ℝ)..t,relativeConvection d Ω (extendPath (model d Ω) u r)
          (extendPath (model d Ω) u r-p.1 r)
          (nativeGradientMap d Ω (extendPath (model d Ω) u r)-nativeGradientMap d Ω (p.1 r))) :
    ∀ t ∈ Icc 0 (horizon n),p.1 t = extendPath (model d Ω) u t := by
  let τ := volume.restrict (Icc 0 (horizon n))
  let U := extendPath (model d Ω) u
  let W (t : ℝ) := U t-p.1 t
  let gu (t : ℝ) := nativeGradientMap d Ω (U t)
  let gv (t : ℝ) := nativeGradientMap d Ω (p.1 t)
  let G (t : ℝ) := gu t-gv t
  let N (t : ℝ) := relativeConvection d Ω (U t) (W t) (G t)
  have hU : Measurable U :=
    ((continuous_extendPath (model d Ω) n).comp
      (continuous_const.prodMk continuous_id)).measurable
  have hW : AEMeasurable W τ := hU.aemeasurable.sub hvel
  have hG : AEMeasurable G τ :=
    (hmap.comp_aemeasurable hU.aemeasurable).sub (hmap.comp_aemeasurable hvel)
  have hiu := graph_nativeGradient_integrable d Ω datum u hu.1
  have hiv := witness_nativeGradient_integrable d Ω p n
  have hiG : Integrable (fun t => ‖G t‖^2) τ := by
    apply ((hiu.add hiv).const_mul (2:ℝ)).mono'
      (hG.norm.pow_const 2).aestronglyMeasurable
    exact Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      have H := norm_sub_le (gu t) (gv t)
      have H' := pow_le_pow_left₀ (norm_nonneg _) H 2
      nlinarith only [H',sq_nonneg (‖gu t‖-‖gv t‖)]
  have hB : ∀ᵐ t ∂τ,‖W t‖^2 ≤ 4*‖datum a‖^2 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have H := comparisonEnergy_bounded_of_graph (model d Ω) datum
      (gradientSq d Ω) hν p u hu.1 t ht
    rw [comparisonEnergy_on_window (model d Ω) p u t ht,norm_sub_rev] at H
    exact H
  obtain ⟨K,hK,hiN,hsp⟩ := GGH_RELATIVE_CONVECTION_TIME_INTEGRABLE
    d hd Ω τ U W G hU.aemeasurable hW hG hν hcal
    (graph_midpointSq_integrable d Ω hν u hu.2) hiG hB
  exact GGH_DIMENSIONAL_PREFIX_COMPARE_OF_CROSS_BALANCE d Ω datum hν hK.le
    p u hu hmap hvel N hiN hcross hsp

end NativeComparison

#check @relativeConvection_aemeasurable
#check @GGH_RELATIVE_CONVECTION_TIME_INTEGRABLE
#check @graph_midpointSq_integrable
#check @GGH_DIMENSIONAL_PREFIX_COMPARE_OF_PHYSICAL_CROSS_BALANCE

end
end AttackOnStokes.Bridges.DimensionalGGHMMSM.O5
