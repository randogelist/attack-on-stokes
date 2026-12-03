import Spine.Bridges.M9_8_Transverse
namespace AttackOnStokes.Bridges.M9_8
noncomputable section
open Set MeasureTheory Filter PeriodicClassical
open scoped ContDiff Topology InnerProductSpace ENNReal
variable {k : ℕ}

private def dir (i : Fin (k+1)) (f : Y k → ℝ) (x : Y k) := fderiv ℝ f x (coordinateVector i)

private theorem ibp_dir {f g : Y k → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hs : HasCompactSupport g) (i : Fin (k+1)) :
    ∫ x, f x * dir i g x = -∫ x, dir i f x * g x := by
  have sm {h : Y k → ℝ} (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (dir i h) := spatial_partial_contDiff hh i
  have hc : HasCompactSupport (dir i g) := hs.fderiv_apply (𝕜 := ℝ) _
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact ((sm hf).continuous.mul hg.continuous).integrable_of_hasCompactSupport hs.mul_left
  · exact (hf.continuous.mul (sm hg).continuous).integrable_of_hasCompactSupport hc.mul_left
  · exact (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hs.mul_left
  · exact fun x _ => hf.differentiable (by simp) x
  · exact fun x _ => hg.differentiable (by simp) x

private theorem average_div_free {W : Y k → Y k} (hW : ContDiff ℝ ∞ W)
    (hd : ∀ b, (∑ i, (fderiv ℝ W b (coordinateVector i)) i) = 0)
    {g : Y k → ℝ} (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
    ∫ b, fderiv ℝ g b (W b) = 0 := by
  let Wi (i : Fin (k+1)) (b : Y k) := W b i
  have sw (i) : ContDiff ℝ ∞ (Wi i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hW
  have diff (i) (b : Y k) : dir i (Wi i) b = (fderiv ℝ W b (coordinateVector i)) i := by
    exact congrArg (fun A : Y k →L[ℝ] ℝ => A (coordinateVector i))
      (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp b (hW.differentiable (by simp) b).hasFDerivAt).fderiv)
  have he (b : Y k) : fderiv ℝ g b (W b) = ∑ i, Wi i b * dir i g b := by
    have hh : W b = ∑ i, W b i • coordinateVector i := by
      ext l
      simp [coordinateVector,Pi.single_apply,apply_ite]
    exact (congrArg (fderiv ℝ g b) hh).trans (by simp [Wi,dir])
  rw [show (fun b => fderiv ℝ g b (W b)) = _ from funext he,integral_finsetSum]
  · simp_rw [ibp_dir (sw _) hg hs]
    rw [Finset.sum_neg_distrib,← integral_finsetSum]
    · have hzero (b : Y k) : (∑ i, dir i (Wi i) b * g b) = 0 := by
        simp only [← Finset.sum_mul,diff,hd,zero_mul]
      simp [hzero]
    · intro i _
      exact ((spatial_partial_contDiff (sw i) i).continuous.mul hg.continuous).integrable_of_hasCompactSupport hs.mul_left
  · intro i _
    exact ((sw i).continuous.mul (spatial_partial_contDiff hg i).continuous).integrable_of_hasCompactSupport
      (hs.fderiv_apply (𝕜 := ℝ) _).mul_left

/-- Transverse advection contributes zero to either weighted force average, for
every smooth solenoidal transverse velocity, without any transverse symmetry. -/
theorem affine_average_cancels_transverse {W : Y k → Y k} (hW : ContDiff ℝ ∞ W)
    (hd : ∀ b, (∑ i, (fderiv ℝ W b (coordinateVector i)) i) = 0)
    {χ : Y k → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) (a c : ℝ) :
    ∫ b, (a * χ b + c) * fderiv ℝ χ b (W b) = 0 := by
  let g (b : Y k) := (a/2) * (χ b * χ b) + c * χ b
  have hg : ContDiff ℝ ∞ g := (contDiff_const.mul (hχ.mul hχ)).add (contDiff_const.mul hχ)
  have hc : HasCompactSupport g := (hs.mul_right.mul_left).add hs.mul_left
  have hdg (b : Y k) : fderiv ℝ g b (W b) = (a * χ b + c) * fderiv ℝ χ b (W b) := by
    have h := (hχ.differentiable (by simp) b).hasFDerivAt
    have he := (((h.mul h).const_mul (a/2)).add (h.const_mul c)).fderiv
    change (fderiv ℝ ((fun y => (a/2) * (χ*χ) y) + fun y => c * χ y) b) (W b) = _
    rw [he]
    simp
    ring
  simpa only [hdg] using average_div_free hW hd hg hc

/-- There is a single affine weight in the cutoff value whose transverse
average removes convection and every solenoidal transverse drift while keeping
a nonzero diffusion coefficient. -/
theorem exists_transverse_average {χ : Y k → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : HasCompactSupport χ) (h0 : χ 0 = 1) (hr : ∀ b, χ b ∈ Icc (0:ℝ) 1) :
    ∃ a c : ℝ, (∫ b, (a*χ b+c)*nonlinearWeight χ b) = 0 ∧
      (∫ b, (a*χ b+c)*lap χ b) ≠ 0 ∧
      ∀ W : Y k → Y k, ContDiff ℝ ∞ W →
        (∀ b, (∑ i, (fderiv ℝ W b (coordinateVector i)) i) = 0) →
        (∫ b, (a*χ b+c)*fderiv ℝ χ b (W b)) = 0 := by
  let d (i : Fin (k+1)) := dir i χ
  have sm (i) : ContDiff ℝ ∞ (d i) := spatial_partial_contDiff hχ i
  have sc (i) : HasCompactSupport (d i) := hs.fderiv_apply (𝕜 := ℝ) _
  have s2 (i) : ContDiff ℝ ∞ (dir i (d i)) := spatial_partial_contDiff (sm i) i
  have c2 (i) : HasCompactSupport (dir i (d i)) := (sc i).fderiv_apply (𝕜 := ℝ) _
  have dl (b : Y k) : lap χ b = ∑ i, dir i (d i) b := rfl
  have int1 (i) : Integrable (fun b => χ b * dir i (d i) b) :=
    (hχ.continuous.mul (s2 i).continuous).integrable_of_hasCompactSupport hs.mul_right
  have li : Integrable (lap χ) := by
    exact integrable_finsetSum _ (fun i _ => (s2 i).continuous.integrable_of_hasCompactSupport (c2 i))
  have ci : Integrable (fun b => χ b * lap χ b) := by
    simp only [dl,Finset.mul_sum]
    exact integrable_finsetSum _ (fun i _ => int1 i)
  have L0 : (∫ b, lap χ b) = 0 := by
    rw [show lap χ = _ from funext dl,integral_finsetSum _ (fun i _ => (s2 i).continuous.integrable_of_hasCompactSupport (c2 i))]
    apply Finset.sum_eq_zero
    intro i _
    simpa [dir] using ibp_dir (f := fun _ => (1:ℝ)) contDiff_const (sm i) (sc i) i
  have LX : (∫ b, χ b * lap χ b) ≠ 0 := by
    intro hzero
    have H (b : Y k) : χ b * lap χ b = ∑ i, χ b * dir i (d i) b := by rw [dl,Finset.mul_sum]
    rw [show (fun b => χ b * lap χ b) = _ from funext H,integral_finsetSum _ (fun i _ => int1 i)] at hzero
    simp_rw [ibp_dir hχ (sm _) (sc _)] at hzero
    rw [Finset.sum_neg_distrib,neg_eq_zero] at hzero
    have hnn (i : Fin (k+1)) : 0 ≤ ∫ b, dir i χ b * d i b := integral_nonneg (fun b => mul_self_nonneg _)
    have ez := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp hzero
    have hd (i : Fin (k+1)) : d i = fun _ => 0 := by
      have hh := (integral_eq_zero_iff_of_nonneg (fun b => mul_self_nonneg (d i b))
        (((sm i).continuous.mul (sm i).continuous).integrable_of_hasCompactSupport (sc i).mul_right)).mp (ez i (Finset.mem_univ _))
      have he := (Continuous.ae_eq_iff_eq volume ((sm i).continuous.mul (sm i).continuous) continuous_const).mp hh
      funext b
      exact mul_self_eq_zero.mp (congrFun he b)
    have hz (b : Y k) : lap χ b = 0 := by simp [dl,hd,dir]
    obtain ⟨y,z,a,c,_,bad⟩ := exists_collar_probe hχ hs hr h0
    simp [hz] at bad
  let q := nonlinearWeight χ
  have qsm : ContDiff ℝ ∞ q := (hχ.pow 2).sub hχ
  have qs : HasCompactSupport q := by
    have h : HasCompactSupport (χ*χ-χ) := hs.mul_right.sub hs
    change HasCompactSupport (fun b => χ b^2 - χ b)
    simpa [pow_two,Pi.mul_def,Pi.sub_def] using h
  have qi : Integrable q := qsm.continuous.integrable_of_hasCompactSupport qs
  have qx : Integrable (fun b => χ b * q b) := (hχ.continuous.mul qsm.continuous).integrable_of_hasCompactSupport qs.mul_left
  have lin (g : Y k → ℝ) (gI : Integrable g) (gx : Integrable (fun b => χ b * g b)) (a c : ℝ) :
      (∫ b, (a*χ b+c)*g b) = a*(∫ b, χ b*g b) + c*(∫ b, g b) := by
    simp_rw [add_mul,mul_assoc]
    rw [integral_add (gx.const_mul a) (gI.const_mul c),integral_const_mul,integral_const_mul]
  by_cases hq : (∫ b, q b) = 0
  · have hge (b : Y k) : 0 ≤ -q b := by
      obtain ⟨hl,hu⟩ := hr b
      dsimp [q,nonlinearWeight]
      nlinarith [mul_nonneg hl (sub_nonneg.mpr hu)]
    have he := (integral_eq_zero_iff_of_nonneg hge qi.neg).mp (by simp only [integral_neg,hq,neg_zero])
    have hh := (Continuous.ae_eq_iff_eq volume qsm.continuous.neg continuous_const).mp he
    have hz (b : Y k) : q b = 0 := neg_eq_zero.mp (congrFun hh b)
    refine ⟨1,0,?_,?_,fun W hw hd => affine_average_cancels_transverse hw hd hχ hs 1 0⟩
    · change (∫ b, (1*χ b+0)*q b) = 0
      simp [hz]
    · simpa using LX
  · let a := ∫ b, q b
    let c := -(∫ b, χ b*q b)
    refine ⟨a,c,?_,?_,fun W hw hd => affine_average_cancels_transverse hw hd hχ hs a c⟩
    · rw [lin q qi qx]
      dsimp [a,c]; ring
    · rw [lin _ li ci,L0,mul_zero,add_zero]
      exact mul_ne_zero hq LX

end
end AttackOnStokes.Bridges.M9_8
