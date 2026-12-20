import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO02Riesz.Spine.Recover
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO02Riesz.Spine.Boundary

/-!
The uniform bound needed to exchange the paired zero sum with every
compact moment. Root countability comes from the existing finite-sites
theorem. No enumeration or simple-root hypothesis is required.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.O02Riesz

open Filter MeasureTheory Set Infrastructure TheEndOfRH GrandReadout GrandReadout.Completed Metric

open scoped Topology

theorem root_countable {Z : ℂ → Prop} (D : Completion Z) : Countable D.Root := by
  classical
  choose sites covers using fun n : ℕ =>
    D.finite_sites (isCompact_closedBall (0:ℂ) (n:ℝ))
  have hs : (⋃ n : ℕ, (↑(sites n) : Set D.Root)).Countable :=
    Set.countable_iUnion (fun n => (sites n).countable_toSet)
  refine Set.countable_univ_iff.mp (hs.mono ?_)
  intro i _
  obtain ⟨n, hn⟩ := exists_nat_gt ‖i.val‖
  exact mem_iUnion.mpr ⟨n, covers n i (by rw [Metric.mem_closedBall, dist_zero_right]; exact hn.le)⟩

variable {K : Type} [Field K] [NumberField K] (F : FieldCompletion K)

def compactZero (i : F.object.completion.Root) : ℝ → ℝ :=
  compactRow (fun x => zeroTerm F x i)

theorem compactZero_linear (rh : DedekindFieldRH K) (i : F.object.completion.Root)
    {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    ‖compactZero F i y‖ ≤ y / 2 * (zeroMass F i * 24) := by
  have hm : 0 ≤ zeroMass F i := by unfold zeroMass; positivity
  rcases hy.1.eq_or_lt with he | hp
  · subst y
    simp [compactZero, compactRow]
  have ht := Real.sqrt_pos.mpr hp
  have hx : 1 ≤ (Real.sqrt y)⁻¹ := by
    rw [← one_div, le_div_iff₀ ht, one_mul]
    simpa using Real.sqrt_le_sqrt hy.2
  unfold compactZero compactRow
  rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ y * Real.sqrt y / 2)]
  have he := zeroTerm_bound F (boundary_free F) rh hx i
  have hu : (Real.sqrt y)⁻¹ ^ ((1:ℝ)/2) ≤ (Real.sqrt y)⁻¹ := by
    simpa using Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1:ℝ)/2 ≤ 1)
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 24)) hm) (by positivity)).trans ?_
  exact le_of_eq (by field_simp <;> ring)

theorem compactZero_bound (rh : DedekindFieldRH K) (i : F.object.completion.Root)
    {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    ‖compactZero F i y‖ ≤ zeroMass F i * 24 := by
  have hm : 0 ≤ zeroMass F i := by unfold zeroMass; positivity
  exact (compactZero_linear F rh i hy).trans
    (mul_le_of_le_one_left (by positivity) (by linarith [hy.2]))

theorem paired_continuous {x : ℝ} (hx : 0 < x) (z : ℂ) :
    ContinuousAt (fun t : ℝ => pairedKernel t z) x := by
  have hp (w : ℂ) := Complex.continuousAt_ofReal_cpow_const x w (Or.inr hx.ne')
  have hd : ContinuousAt (fun t : ℝ => (2:ℂ) / (t:ℂ)) x :=
    continuousAt_const.div Complex.continuous_ofReal.continuousAt
      (Complex.ofReal_ne_zero.mpr hx.ne')
  unfold pairedKernel
  exact ((((hp z).div_const _).sub ((hp (z-2)).div_const _)).add continuousAt_const).sub
    (hd.div_const _)

private theorem single_positive (m : ℝ) (z : ℂ) {y : ℝ} (hp : 0 < y) :
    ContinuousAt (fun t : ℝ =>
      t * Real.sqrt t / 2 * (m * (pairedKernel (Real.sqrt t)⁻¹ z).re)) y := by
  have hs : ContinuousAt (fun t : ℝ => (Real.sqrt t)⁻¹) y :=
    Real.continuous_sqrt.continuousAt.inv₀ (Real.sqrt_pos.mpr hp).ne'
  have hk := paired_continuous (x := (Real.sqrt y)⁻¹) (inv_pos.mpr (Real.sqrt_pos.mpr hp)) z
  have hq := hk.comp' (x := y) (f := fun t : ℝ => (Real.sqrt t)⁻¹) hs
  have hr := Complex.continuous_re.continuousAt.comp' (x := y)
    (f := fun t : ℝ => pairedKernel (Real.sqrt t)⁻¹ z) hq
  have hm : ContinuousAt (fun _ : ℝ => m) y := continuousAt_const
  have hw : ContinuousAt (fun t : ℝ => t * Real.sqrt t / 2) y := by fun_prop
  exact hw.mul (hm.mul hr)

theorem compactZero_single (rh : DedekindFieldRH K) (i : F.object.completion.Root) :
    ContinuousOn (compactZero F i) (Icc 0 1) := by
  intro y hy
  rcases hy.1.eq_or_lt with he | hp
  · subst y
    have hz : compactZero F i 0 = 0 := by simp [compactZero, compactRow]
    rw [ContinuousWithinAt, hz]
    have hc : Continuous (fun t : ℝ => t/2 * (zeroMass F i * 24)) := by fun_prop
    have ht : Tendsto (fun t : ℝ => t/2 * (zeroMass F i * 24))
        (𝓝[Icc (0:ℝ) 1] 0) (𝓝 0) := by
      simpa only [zero_div, zero_mul] using
        (hc.continuousWithinAt (x := 0) (s := Icc (0:ℝ) 1)).tendsto
    exact squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun _ h =>
      compactZero_linear F rh i h) ht
  · exact (single_positive (F.object.completion.mass i : ℝ) (1/2 + i.val) hp).continuousWithinAt

theorem compactZero_cont (ho : F.object.OrderBound) (rh : DedekindFieldRH K)
    (hc : ∀ i, ContinuousOn (compactZero F i) (Icc 0 1)) :
    ContinuousOn (fun y => ∑' i, compactZero F i y) (Icc 0 1) := by
  have hm : Summable (zeroMass F) := field_reciprocal_mass F ho
  exact continuousOn_tsum hc (hm.mul_right 24) (fun i _ hy => compactZero_bound F rh i hy)

theorem compactZero_interchange (ho : F.object.OrderBound) (rh : DedekindFieldRH K)
    (hc : ∀ i, ContinuousOn (compactZero F i) (Icc 0 1)) (j : ℕ) :
    (∫ y in Icc (0:ℝ) 1, (∑' i, compactZero F i y) * y^j) =
      ∑' i, (∫ y in Icc (0:ℝ) 1, compactZero F i y * y^j) := by
  let _ : Countable F.object.completion.Root := root_countable _
  let G (i : F.object.completion.Root) (y : ℝ) := compactZero F i y * y^j
  have hI (i) : IntegrableOn (G i) (Icc 0 1) :=
    ((hc i).mul (continuousOn_id.pow j)).integrableOn_Icc
  have hm : Summable (zeroMass F) := field_reciprocal_mass F ho
  have hs : Summable (fun i => ∫ y in Icc (0:ℝ) 1, ‖G i y‖) := by
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg (fun _ => norm_nonneg _))
      (fun i => ?_) (hm.mul_right 24)
    calc
      _ ≤ ∫ _y in Icc (0:ℝ) 1, zeroMass F i * 24 := by
        have hconst : IntegrableOn (fun _ : ℝ => zeroMass F i * 24) (Icc 0 1) :=
          continuousOn_const.integrableOn_Icc
        apply setIntegral_mono_on (hI i).norm hconst measurableSet_Icc
        intro y hy
        change ‖compactZero F i y * y^j‖ ≤ zeroMass F i * 24
        rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hy.1 j)]
        exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hy.1 hy.2)).trans
          (compactZero_bound F rh i hy)
      _ = _ := by simp [setIntegral_const, Real.volume_real_Icc]
  simpa only [G, tsum_mul_right] using
    (integral_tsum_of_summable_integral_norm (F := G)
      (μ := volume.restrict (Icc 0 1)) hI hs).symm

def finiteSide (x : ℝ) : ℝ :=
  x/2 - 1 + 1/(2*x) - archTerm x 1 -
    ∑ k, archTerm x (F.gamma.shift k)

theorem compact_spectral_eq (y : ℝ) :
    compactRow (spectralSide F) y =
      compactRow (finiteSide F) y - ∑' i, compactZero F i y := by
  simp only [spectralSide, finiteSide, compactZero, compactRow, mul_sub, tsum_mul_left]

/-- Every input here is either a finite collection of elementary
kernels or a single zero term. There is no integral of a zero sum
among the assumptions. -/
structure KernelMoments : Prop where
  finite_cont : ContinuousOn (compactRow (finiteSide F)) (Icc 0 1)
  finite_eval : ∀ j : ℕ, compactMoment (finiteSide F) j =
    (1 / (samplePoint (j+1) - 1) - 1 / (samplePoint (j+1) + 1) -
      ∑ k, 1 / (samplePoint (j+1) + F.gamma.shift k)).re /
      ((degreeAt (j+1) : ℝ) * ((degreeAt (j+1) : ℝ) + 1))
  single_eval : ∀ (j : ℕ) i, (∫ y in Icc (0:ℝ) 1, compactZero F i y * y^j) =
    (F.object.completion.pole (j+1) i - F.object.completion.pole (j+1+1) i) /
      ((degreeAt (j+1) : ℝ) * ((degreeAt (j+1) : ℝ) + 1))

theorem moments_of_kernels (ho : F.object.OrderBound) (rh : DedekindFieldRH K)
    (kernels : KernelMoments F) : MomentData F := by
  have hc := compactZero_cont F ho rh (compactZero_single F rh)
  refine ⟨?_, ?_⟩
  · exact (kernels.finite_cont.sub hc).congr (fun y _ => compact_spectral_eq F y)
  · intro j
    have hj : ContinuousOn (fun y : ℝ => y^j) (Icc 0 1) := continuousOn_id.pow j
    have hfin := kernels.finite_eval j
    unfold compactMoment at hfin ⊢
    simp only [compact_spectral_eq, sub_mul]
    have hf : IntegrableOn (fun y => compactRow (finiteSide F) y * y^j) (Icc (0:ℝ) 1) :=
      (kernels.finite_cont.mul hj).integrableOn_Icc
    have hz : IntegrableOn (fun y => (∑' i, compactZero F i y) * y^j) (Icc (0:ℝ) 1) :=
      (hc.mul hj).integrableOn_Icc
    rw [integral_sub hf hz, hfin, compactZero_interchange F ho rh (compactZero_single F rh) j]
    simp_rw [kernels.single_eval j]
    rw [tsum_div_const, sub_div]

end Secondgen.Admission.OddURH.O02Riesz

end
