import StrongMeasuremanGaussianModes
import ModifiedNSE.DimensionInitial

/-! Reconstruction of a real, transverse Fourier pair in the normalized
Gaussian basis on the period-one three-torus. -/

namespace StrongMeasureman.TorusGaussian

/-- The selected half-lattice and its reflection exhaust the nonzero lattice. -/
theorem positive_or_neg_positive {k : Frequency} (hk : k ≠ 0) : Positive k ∨ Positive (-k) := by
  classical
  let nz : Finset (Fin 3) := Finset.univ.filter (fun i ↦ k i ≠ 0)
  have hn : nz.Nonempty := by
    by_contra he
    apply hk
    funext j
    by_contra h
    exact he ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  let i := nz.min' hn
  have hi : k i ≠ 0 := (Finset.mem_filter.mp (nz.min'_mem hn)).2
  have he (j : Fin 3) (hj : j < i) : k j = 0 := by
    by_contra hnz
    have := nz.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)
    exact (not_le_of_gt hj) this
  rcases lt_or_gt_of_ne hi with h | h
  · right
    refine ⟨i, neg_pos.mpr h, fun j hj ↦ ?_⟩
    change -(k j) = 0
    simp [he j hj]
  · exact Or.inl ⟨i, h, he⟩

private def signedFrequency (p : HalfLattice × Bool) : Frequency :=
  if p.2 then -p.1.val else p.1.val

private theorem signedFrequency_injective : Function.Injective signedFrequency := by
  rintro ⟨k,b⟩ ⟨l,c⟩ h
  cases b <;> cases c <;> simp only [signedFrequency, Bool.false_eq_true, if_false, if_true, neg_inj] at h
  · exact Prod.ext (Subtype.ext h) rfl
  · exfalso
    apply positive_add_ne_zero k.property l.property
    rw [h]
    simp
  · exfalso
    apply positive_add_ne_zero k.property l.property
    rw [← h]
    simp
  · exact Prod.ext (Subtype.ext h) rfl

theorem hasSum_signed_pairs {E : Type*} [NormedAddCommGroup E] {f : Frequency → E} {a : E}
    (hs : HasSum f a) (hz : f 0 = 0) :
    HasSum (fun k : HalfLattice ↦ f k.val + f (-k.val)) a := by
  have hsub : HasSum (f ∘ signedFrequency) a := by
    apply (signedFrequency_injective.hasSum_iff _).mpr hs
    intro k hk
    by_contra h
    have hk0 : k ≠ 0 := fun h0 ↦ h (h0 ▸ hz)
    rcases positive_or_neg_positive hk0 with hp | hm
    · exact hk ⟨(⟨k,hp⟩,false),rfl⟩
    · exact hk ⟨(⟨-k,hm⟩,true),neg_neg k⟩
  apply hsub.prod_fiberwise
  intro k
  simpa [Function.comp_def, signedFrequency, add_comm] using
    hasSum_fintype (fun s : Bool ↦ (f ∘ signedFrequency) (k,s))

end StrongMeasureman.TorusGaussian

namespace StrongMeasureman.TorusExpansion

open MeasureTheory ModifiedNSE TorusModes TorusGaussian
open scoped RealInnerProductSpace Matrix

noncomputable section

private def coeffPart (a : Physical.Field 3) (k : TorusGaussian.Frequency) (imag : Bool) : Vector :=
  WithLp.toLp 2 fun i => if imag then (Physical.coeff a k i).im else (Physical.coeff a k i).re

private theorem real_coeff_neg (a : Physical.Field 3) (k : TorusGaussian.Frequency) (i : Fin 3) :
    Physical.coeff a (-k) i = star (Physical.coeff a k i) := by
  unfold Physical.coeff UnitAddTorus.mFourierCoeff
  simp only [neg_neg, smul_eq_mul, Complex.star_def]
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  simp [UnitAddTorus.mFourier_neg]

private theorem perp_coeffPart (a : Physical.Field 3) (ha : Periodic.Admissible a)
    (k : TorusGaussian.Frequency) (imag : Bool) : ⟪direction k, coeffPart a k imag⟫ = 0 := by
  have h := DimensionInitial.physical_coeff_solenoidal a ha k
  cases imag
  · have u := congrArg Complex.re h
    simpa [direction, coeffPart, EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct,
      Complex.re_sum, Complex.mul_re, mul_comm] using u
  · have u := congrArg Complex.im h
    simpa [direction, coeffPart, EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct,
      Complex.im_sum, Complex.mul_im, mul_comm] using u

/-- Coordinates of a transverse real vector in the oriented two-dimensional
polarization basis. -/
theorem sum_polarization (k : TorusGaussian.Frequency) (hk : k ≠ 0) (v : Vector)
    (hv : ⟪direction k, v⟫ = 0) :
    ∑ p, ⟪polarization k p, v⟫ • polarization k p = v := by
  let W := (ℝ ∙ direction k)ᗮ
  let w : W := ⟨v, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hv⟩
  have h := congrArg (fun y : W => (y : Vector)) ((polarizationBasis k hk).sum_repr' w)
  simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner,
    polarizationBasis_apply] using h

/-- With the positive sign in Fourier synthesis, a normalized sine reads
minus the imaginary part of the coefficient at the positive lattice point. -/
def realCoefficient (a : Physical.Field 3) (j : Index) : ℝ :=
  (if j.2.2 then -Real.sqrt 2 else Real.sqrt 2) *
    ⟪polarization j.1.val j.2.1, coeffPart a j.1.val j.2.2⟫

theorem abs_realCoefficient_le (a : Physical.Field 3) (j : Index) :
    |realCoefficient a j| ≤ Real.sqrt 2 * ∑ i : Fin 3, ‖Physical.coeff a j.1.val i‖ := by
  have hp := (orthonormal_polarization j.1.val (freq_ne_zero j.1)).1 j.2.1
  have h (i : Fin 3) : |polarization j.1.val j.2.1 i| ≤ 1 := by
    simpa only [Real.norm_eq_abs, hp] using (PiLp.norm_apply_le (polarization j.1.val j.2.1) i)
  have hc (i : Fin 3) : |coeffPart a j.1.val j.2.2 i| ≤ ‖Physical.coeff a j.1.val i‖ := by
    unfold coeffPart
    cases j.2.2
    · exact Complex.abs_re_le_norm _
    · exact Complex.abs_im_le_norm _
  unfold realCoefficient
  rw [abs_mul]
  have hscale : |if j.2.2 then -Real.sqrt 2 else Real.sqrt 2| = Real.sqrt 2 := by
    cases j.2.2 <;> simp
  rw [hscale]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  rw [abs_mul]
  exact ((mul_le_mul (hc i) (h i) (abs_nonneg _) (norm_nonneg _))).trans_eq (mul_one _)

def fourierTerm (a : Physical.Field 3) (k : TorusGaussian.Frequency) (x : Periodic.Torus 3) : Vector :=
  WithLp.toLp 2 fun i => (UnitAddTorus.mFourier k x * Physical.coeff a k i).re

theorem wave_pair_expansion (a : Physical.Field 3) (ha : Periodic.Admissible a)
    (k : HalfLattice) (x : Periodic.Torus 3) :
    ∑ p : Fin 2, ∑ s : Bool, realCoefficient a (k,p,s) • wave k.val p s x =
      fourierTerm a k.val x + fourierTerm a (-k.val) x := by
  let z := UnitAddTorus.mFourier k.val x
  let r := coeffPart a k.val false
  let t := coeffPart a k.val true
  calc
    _ = (2 * z.re) • r - (2 * z.im) • t := by
      conv_rhs =>
        rw [← sum_polarization k.val (freq_ne_zero k) r (perp_coeffPart a ha _ false),
          ← sum_polarization k.val (freq_ne_zero k) t (perp_coeffPart a ha _ true)]
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro p _
      simp only [Fintype.sum_bool, realCoefficient, wave, trig, Bool.false_eq_true,
        if_false, if_true, smul_smul, ← neg_smul, sub_eq_add_neg]
      dsimp only [z, r, t]
      ext i
      simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      ring_nf
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    _ = _ := by
      ext i
      simp [fourierTerm, z, r, t, coeffPart, PiLp.smul_apply, PiLp.sub_apply,
        PiLp.add_apply, real_coeff_neg, UnitAddTorus.mFourier_neg,
        Complex.mul_re]
      ring

private theorem fourierTerm_zero (a : Physical.Field 3) (ha : Periodic.Admissible a)
    (x : Periodic.Torus 3) : fourierTerm a 0 x = 0 := by
  have hc : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simpa only [ENNReal.ofReal_one, one_smul] using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
  have hv : (volume : Measure (Periodic.Torus 3)) = Measure.pi
      (fun _ : Fin 3 => (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
    change Measure.pi (fun _ : Fin 3 => (volume : Measure UnitAddCircle)) = _
    rw [hc]
  have hi : Integrable a volume := (InitialEnergy.continuous_of_admissible ha).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  ext i
  have h0 : Physical.coeff a 0 i = 0 := by
    unfold Physical.coeff UnitAddTorus.mFourierCoeff
    simp only [neg_zero, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, one_smul]
    change (∫ x, (a x i : ℂ) ∂Measure.pi (fun _ : Fin 3 => AddCircle.haarAddCircle)) = 0
    rw [← hv, integral_complex_ofReal]
    let L : Vector →L[ℝ] ℝ := EuclideanSpace.proj i
    change ((∫ x, L (a x) : ℝ) : ℂ) = _
    rw [L.integral_comp_comm hi, ha.2.2, map_zero, Complex.ofReal_zero]
  simp [fourierTerm, h0]

private theorem hasSum_fourierTerms (a : Physical.Field 3) (ha : Periodic.Admissible a)
    (x : Periodic.Torus 3) : HasSum (fun k => fourierTerm a k x) (a x) := by
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  suffices H : HasSum (fun k i => (UnitAddTorus.mFourier k x * Physical.coeff a k i).re)
      (WithLp.ofLp (a x)) from L.symm.toContinuousLinearMap.hasSum H
  apply Pi.hasSum.mpr
  intro i
  have hc : Summable (fun k => ‖Physical.coeff a k i‖) := by
    simpa only [LatticeMoments.wienerWeight, pow_zero, one_mul] using
      LatticeMoments.physical_moment_summable a ha 0 i
  have hs : Summable (fun k => UnitAddTorus.mFourier k x * Physical.coeff a k i) := by
    apply Summable.of_norm_bounded hc
    intro k
    simp [UnitAddTorus.mFourier, norm_prod, fourier_apply, Circle.norm_coe]
  have h : HasSum (fun k => UnitAddTorus.mFourier k x * Physical.coeff a k i) (a x i : ℂ) := by
    rw [← PhysicalFourierSynthesis.scalar_coeff a ha i x]
    exact hs.hasSum
  exact Complex.reCLM.hasSum h

/-- It suffices to group any convergent real mode series into its four
polarization/phase terms per positive frequency. -/
private theorem hasSum_real_of_pairs (a : Physical.Field 3) (ha : Periodic.Admissible a)
    (x : Periodic.Torus 3)
    (hs : Summable (fun j : Index => realCoefficient a j • wave j.1.val j.2.1 j.2.2 x))
    (hpair : HasSum (fun k : HalfLattice => fourierTerm a k.val x + fourierTerm a (-k.val) x) (a x)) :
    HasSum (fun j : Index => realCoefficient a j • wave j.1.val j.2.1 j.2.2 x) (a x) := by
  let f (j : Index) := realCoefficient a j • wave j.1.val j.2.1 j.2.2 x
  have hf (k : HalfLattice) : HasSum (fun b : Fin 2 × Bool => f (k,b))
      (fourierTerm a k.val x + fourierTerm a (-k.val) x) := by
    rw [← wave_pair_expansion a ha k x, ← Fintype.sum_prod_type']
    exact hasSum_fintype _
  have hx := hs.hasSum.prod_fiberwise hf
  exact hx.unique hpair ▸ hs.hasSum


private theorem summable_real_terms (a : Physical.Field 3) (ha : Periodic.Admissible a)
    (x : Periodic.Torus 3) :
    Summable (fun j : Index => realCoefficient a j • wave j.1.val j.2.1 j.2.2 x) := by
  let mass (k : HalfLattice) := ∑ i : Fin 3, ‖Physical.coeff a k.val i‖
  have hc (i : Fin 3) : Summable (fun k : TorusGaussian.Frequency => ‖Physical.coeff a k i‖) := by
    simpa only [LatticeMoments.wienerWeight, pow_zero, one_mul] using LatticeMoments.physical_moment_summable a ha 0 i
  have hm : Summable mass := by
    exact (summable_sum (s := Finset.univ) (fun i _ => hc i)).comp_injective Subtype.val_injective
  have ht : Summable (fun _ : Fin 2 × Bool => (1 : ℝ)) := (hasSum_fintype _).summable
  have hmass : Summable (fun j : Index => mass j.1) := by
    simpa only [mul_one] using hm.mul_of_nonneg ht
      (fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (fun _ => zero_le_one)
  apply Summable.of_norm_bounded ((hmass.mul_left (Real.sqrt 2)).mul_right (Real.sqrt 2))
  intro j
  rw [norm_smul, Real.norm_eq_abs]
  have hw := codedWave_field_norm j.1.val (freq_ne_zero j.1) j.2.1 j.2.2 x
  rw [codedWave_field] at hw
  exact mul_le_mul (abs_realCoefficient_le a j) hw (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _))


/-- Every admissible real periodic datum has the pointwise Fourier expansion
in the fixed law's normalized real polarization modes. -/
theorem hasSum_real_expansion (a : Physical.Field 3) (ha : Periodic.Admissible a)
    (x : Periodic.Torus 3) :
    HasSum (fun j : Index => realCoefficient a j • wave j.1.val j.2.1 j.2.2 x) (a x) :=
  by
    apply hasSum_real_of_pairs a ha x (summable_real_terms a ha x)
    exact TorusGaussian.hasSum_signed_pairs (f := fun k => fourierTerm a k x) (a := a x)
      (hasSum_fourierTerms a ha x) (fourierTerm_zero a ha x)

#print axioms hasSum_real_expansion
#print axioms sum_polarization
#print axioms abs_realCoefficient_le
#print axioms wave_pair_expansion

end
end StrongMeasureman.TorusExpansion
