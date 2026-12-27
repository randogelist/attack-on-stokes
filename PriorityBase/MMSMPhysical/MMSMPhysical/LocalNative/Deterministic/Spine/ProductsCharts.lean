import MMSMPhysical.LocalNative.Deterministic.Spine.ProductsGrowth
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! P1 on the two native frequency charts. The lattice estimate
excludes the zero mode for ρ and includes it for the Bessel radius. -/

noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter
open scoped ENNReal InnerProductSpace ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace MMSMPhysical.LocalNative.Deterministic
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]

private theorem from_growth (M : Chart d Ω) (hd : 2 ≤ d)
    [MeasurableAdd₂ Ω] [MeasurableNeg Ω] [SFinite M.μ]
    [M.μ.IsAddRightInvariant] [M.μ.IsAddLeftInvariant] [M.μ.IsNegInvariant]
    (hm : Measurable (wave M)) (ha : ∀ z w, wave M (z+w) = wave M z + wave M w)
    (hr : ∀ z, ‖wave M z‖ = M.ρ z)
    (g : ProductIntegral.Growth M.μ M.ρ d)
    (b : ProductIntegral.Growth M.μ M.bessel d) : ProductFacts M := by
  have hb : Measurable M.bessel := by
    have h := M.meas
    unfold Chart.bessel
    fun_prop
  have hp (z : Ω) := (M.bessel_pos z).le
  refine RadialFacts.products ?_ hd
  exact ⟨inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    hm,ha,hr,g.moment M.meas M.nonneg (d-1) 1 (by omega) le_rfl (by omega),
    g.moment M.meas M.nonneg 1 (d-1) le_rfl (by omega) (by omega),
    b.moment hb hp (d-1) 1 (by omega) le_rfl (by omega),
    b.moment hb hp 1 (d-1) le_rfl (by omega) (by omega)⟩

private theorem angle_growth (d : ℕ) (hd : 2 ≤ d) (f : Euclidean.Space d → ℝ)
    (h : ∀ w, ‖w‖ ≤ f w) : ProductIntegral.Growth (angular d).μ f d := by
  letI : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  let c := Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ)/2 + 1)
  let a := Euclidean.inverseVolumeFactor d
  let v := ENNReal.ofReal a * ENNReal.ofReal c
  have hv : v ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine ⟨v.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro t ht
  have sub : {w | 0 < f w ∧ f w ≤ t} ⊆ Metric.closedBall 0 t := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (h w).trans hw.2
  apply (measure_mono sub).trans
  change (ENNReal.ofReal a • (volume : Measure (Euclidean.Space d))) (Metric.closedBall 0 t) ≤ _
  rw [Measure.smul_apply, smul_eq_mul, EuclideanSpace.volume_closedBall (Fin d), Fintype.card_fin,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hv, ENNReal.ofReal_pow ht.le]
  dsimp only [v,c]
  exact le_of_eq (by ac_rfl)

theorem angular_productFacts (d : ℕ) (hd : 2 ≤ d) : ProductFacts (angular d) := by
  letI : SFinite (angular d).μ := by
    change SFinite ((Euclidean.inverseVolumeFactor d).toNNReal • (volume : Measure (Euclidean.Space d)))
    infer_instance
  letI : (angular d).μ.IsAddRightInvariant := by
    change (ENNReal.ofReal (Euclidean.inverseVolumeFactor d) • volume :
      Measure (Euclidean.Space d)).IsAddRightInvariant
    infer_instance
  letI : (angular d).μ.IsAddLeftInvariant := by
    change (ENNReal.ofReal (Euclidean.inverseVolumeFactor d) • volume :
      Measure (Euclidean.Space d)).IsAddLeftInvariant
    infer_instance
  letI : (angular d).μ.IsNegInvariant := by
    constructor
    change Measure.map Neg.neg (ENNReal.ofReal (Euclidean.inverseVolumeFactor d) • volume :
      Measure (Euclidean.Space d)) = _
    rw [Measure.map_smul, Measure.map_neg_eq_self] <;> rfl
  apply from_growth (angular d) hd
  · unfold wave
    apply (PiLp.continuous_toLp 2 _).measurable.comp
    apply measurable_pi_lambda
    intro i
    exact Complex.continuous_ofReal.measurable.comp (EuclideanSpace.proj i).continuous.measurable
  · intro z w
    ext i : 1
    simp [wave,angular]
  · intro z
    change ‖wave (angular d) z‖ = ‖z‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [wave,angular,Complex.norm_real]
  · exact angle_growth d hd _ fun _ => le_rfl
  · exact angle_growth d hd _ (rho_le_bessel (angular d))

private theorem lattice_sq (w : Mode d) :
    (lattice d).ρ w ^ 2 = (2 * Real.pi)^2 * ∑ j, (w j : ℝ)^2 := by
  have he : (latticeSq w : ℝ) = ∑ j, (w j : ℝ)^2 := by simp [latticeSq]
  change (2 * Real.pi * Real.sqrt (latticeSq w : ℝ)) ^ 2 = _
  rw [he,mul_pow,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

private theorem coord_le (w : Mode d) (j : Fin d) : |(w j : ℝ)| ≤ (lattice d).ρ w := by
  apply le_of_sq_le_sq _ ((lattice d).nonneg w)
  rw [sq_abs,lattice_sq]
  have hi : (w j : ℝ)^2 ≤ ∑ i, (w i : ℝ)^2 :=
    Finset.single_le_sum (fun (i : Fin d) _ => sq_nonneg (w i : ℝ)) (Finset.mem_univ j)
  exact hi.trans (le_mul_of_one_le_left ((sq_nonneg _).trans hi)
    (one_le_pow₀ (by linarith [Real.pi_gt_three])))

private theorem lattice_gap (w : Mode d) (h : 0 < (lattice d).ρ w) : 1 ≤ (lattice d).ρ w := by
  have hn : ∃ j, w j ≠ 0 := by
    by_contra! hz
    have hh := lattice_sq w
    simp [hz] at hh
    nlinarith [pow_pos h 2]
  obtain ⟨j,hj⟩ := hn
  have hj' : 1 ≤ (w j).natAbs := Int.natAbs_pos.mpr hj
  have hc : (1:ℝ) ≤ ((w j).natAbs : ℝ) := by exact_mod_cast hj'
  apply le_trans _ (coord_le w j)
  simpa using hc

private theorem lattice_growth (d : ℕ) (f : Mode d → ℝ)
    (hs : ∀ w, (lattice d).ρ w ≤ f w) (hg : ∀ w, 0 < f w → 1 ≤ f w) :
    ProductIntegral.Growth (lattice d).μ f d := by
  refine ⟨(3:ℝ)^d, by positivity, ?_⟩
  intro t ht
  by_cases ht' : 1 ≤ t
  · let R := ⌊t⌋₊
    let box := Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(R:ℤ)) R)
    have size : (Finset.Icc (-(R:ℤ)) R).card = 2*R+1 := by rw [Int.card_Icc]; omega
    have sub : {w | 0 < f w ∧ f w ≤ t} ⊆ (box : Set (Mode d)) := by
      intro w hw
      apply Fintype.mem_piFinset.mpr
      intro j
      have ha := ((coord_le w j).trans (hs w)).trans hw.2
      have hb : ((w j).natAbs : ℝ) ≤ t := by simpa using ha
      have hc : (w j).natAbs ≤ R := Nat.le_floor hb
      apply Finset.mem_Icc.mpr
      omega
    apply (measure_mono sub).trans
    change Measure.count (box : Set (Mode d)) ≤ _
    rw [Measure.count_apply_finset]
    simp only [box,Fintype.card_piFinset,size,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    rw [← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    push_cast
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have hR : (R : ℝ) ≤ t := Nat.floor_le ht.le
    linarith
  · have he : {w | 0 < f w ∧ f w ≤ t} = ∅ := by
      ext w
      exact iff_of_false (fun hw => ht' ((hg w hw.1).trans hw.2)) (Set.notMem_empty _)
    rw [he,measure_empty]
    exact zero_le

theorem lattice_productFacts (d : ℕ) (hd : 2 ≤ d) : ProductFacts (lattice d) := by
  letI : SFinite (lattice d).μ := by change SFinite (Measure.count : Measure (Mode d)); infer_instance
  letI : (lattice d).μ.IsAddRightInvariant := by
    change (Measure.count : Measure (Mode d)).IsAddRightInvariant
    infer_instance
  letI : (lattice d).μ.IsAddLeftInvariant := by
    change (Measure.count : Measure (Mode d)).IsAddLeftInvariant
    infer_instance
  letI : (lattice d).μ.IsNegInvariant := by
    change (Measure.count : Measure (Mode d)).IsNegInvariant
    infer_instance
  apply from_growth (lattice d) hd
  · exact measurable_of_countable _
  · intro z w
    ext i : 1
    simp [wave,lattice,mul_add]
  · intro z
    apply (sq_eq_sq₀ (norm_nonneg _) ((lattice d).nonneg z)).mp
    rw [EuclideanSpace.norm_sq_eq,lattice_sq,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change ‖((2 * Real.pi * (z i : ℝ) : ℝ) : ℂ)‖^2 = _
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow]
  · exact lattice_growth d _ (fun _ => le_rfl) lattice_gap
  · exact lattice_growth d _ (rho_le_bessel (lattice d)) (fun w _ => (lattice d).one_le_bessel w)

end MMSMPhysical.LocalNative.Deterministic
end

