import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import MethbokeAddon.QuasiFeffermanA.LeraySolenoidal
import MethbokeAddon.QuasiFeffermanA.H1Spectral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

open MeasureTheory FourierTransform
open scoped FourierTransform ENNReal NNReal Topology BigOperators

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA MethbokeAddon.QuasiFeffermanA.H1Spectral
open QFA.Endpoints.Agmon (ComplexL2)
open QFA.Endpoints.Representation QFA.LC001SpectralReduction

/-- The dimensional Fourier weight on a physical whole-space H¹ slice in
dimension three gives the actual enstrophy divided by the derivative
normalization factor. -/
theorem wholeSpaceThree_enstrophy_eq_fourier_lintegral (u : PhysicalH1) :
    ENNReal.ofReal (physicalH1Enstrophy u) =
      ENNReal.ofReal (4 * Real.pi ^ 2) *
        (∫⁻ ξ : Space,
          ENNReal.ofReal (‖ξ‖ ^ 2) *
            ENNReal.ofReal (‖(𝓕 (complexifyL2 (physicalH1Velocity u)) : ComplexL2) ξ‖ ^ 2)) := by
  let f : Space → ℝ := fun ξ =>
    ‖ξ‖ ^ 2 * ‖(𝓕 (complexifyL2 (physicalH1Velocity u)) : ComplexL2) ξ‖ ^ 2
  have hint : Integrable f volume := physicalH1_fourier_enstrophy_integrable u
  have hn : ∀ᵐ ξ ∂volume, 0 ≤ f ξ :=
    Filter.Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [physicalH1_enstrophy_eq_fourier, ENNReal.ofReal_mul (by positivity)]
  change ENNReal.ofReal (4 * Real.pi ^ 2) * ENNReal.ofReal (∫ ξ, f ξ) = _
  rw [ofReal_integral_eq_lintegral_ofReal hint hn]
  congr 1
  apply lintegral_congr
  intro ξ
  exact ENNReal.ofReal_mul (sq_nonneg _)

/-- Squaring the slice identity and integrating over the open time window
preserves the exact Fourier-to-enstrophy normalization. -/
theorem wholeSpaceThree_enstrophy_time_budget (u : ℝ → PhysicalH1) (T : ℝ) :
    (∫⁻ t in Set.Ioo 0 T, ENNReal.ofReal (physicalH1Enstrophy (u t)) ^ 2) =
      ENNReal.ofReal (4 * Real.pi ^ 2) ^ 2 *
        (∫⁻ t in Set.Ioo 0 T,
          (∫⁻ ξ : Space, ENNReal.ofReal (‖ξ‖ ^ 2) *
            ENNReal.ofReal (‖(𝓕 (complexifyL2 (physicalH1Velocity (u t))) : ComplexL2) ξ‖ ^ 2)) ^ 2) := by
  calc
    _ = ∫⁻ t in Set.Ioo 0 T, ENNReal.ofReal (4 * Real.pi ^ 2) ^ 2 *
        (∫⁻ ξ : Space, ENNReal.ofReal (‖ξ‖ ^ 2) *
          ENNReal.ofReal (‖(𝓕 (complexifyL2 (physicalH1Velocity (u t))) : ComplexL2) ξ‖ ^ 2)) ^ 2 := by
      apply lintegral_congr
      intro t
      rw [wholeSpaceThree_enstrophy_eq_fourier_lintegral, mul_pow]
    _ = _ := lintegral_const_mul' _ _ (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne

/-- The spatial Sobolev estimate for smooth compactly supported velocities in
whole-space dimension three, with the exponents used by Fourierman. -/
theorem wholeSpaceThree_compactSupport_L6 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] :
    ∃ C : ℝ≥0, ∀ v : Space → F, ContDiff ℝ 1 v → HasCompactSupport v →
      eLpNorm v 6 volume ≤ C * eLpNorm (fderiv ℝ v) 2 volume := by
  refine ⟨SNormLESNormFDerivOfEqConst F (volume : Measure Space) 2, ?_⟩
  intro v hv hcompact
  have hdim : Module.finrank ℝ Space = 3 := by simp [Space]
  have hpos : 0 < Module.finrank ℝ Space := by rw [hdim]; decide
  have hexp : ((6 : ℝ≥0) : ℝ)⁻¹ =
      ((2 : ℝ≥0) : ℝ)⁻¹ - (Module.finrank ℝ Space : ℝ)⁻¹ := by
    rw [hdim]
    norm_num
  simpa using eLpNorm_le_eLpNorm_fderiv_of_eq (volume : Measure Space)
    hv hcompact (p := 2) (p' := 6) (by norm_num) hpos hexp

/-- The compact-support Sobolev bound passes to an a.e. limit whenever the
approximating derivative norms converge to the physical derivative norm. -/
theorem wholeSpaceThree_L6_of_compact_approximation {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] :
    ∃ C : ℝ≥0, ∀ (v : Space → F) (vₙ : ℕ → Space → F) (D : ℝ≥0∞),
      (∀ n, ContDiff ℝ 1 (vₙ n)) →
      (∀ n, HasCompactSupport (vₙ n)) →
      (∀ᵐ x ∂(volume : Measure Space), Filter.Tendsto (fun n => vₙ n x)
        Filter.atTop (𝓝 (v x))) →
      Filter.Tendsto (fun n => eLpNorm (fderiv ℝ (vₙ n)) 2 volume)
        Filter.atTop (𝓝 D) →
      eLpNorm v 6 volume ≤ C * D := by
  obtain ⟨C, hC⟩ := wholeSpaceThree_compactSupport_L6 (F := F)
  refine ⟨C, ?_⟩
  intro v vₙ D hs hc hv hD
  have hscaled : Filter.Tendsto
      (fun n => (C : ℝ≥0∞) * eLpNorm (fderiv ℝ (vₙ n)) 2 volume)
      Filter.atTop (𝓝 ((C : ℝ≥0∞) * D)) :=
    (ENNReal.continuous_const_mul ENNReal.coe_ne_top).continuousAt.tendsto.comp hD
  calc
    _ ≤ Filter.atTop.liminf (fun n => eLpNorm (vₙ n) 6 volume) :=
      Lp.eLpNorm_lim_le_liminf_eLpNorm
        (fun n => (hs n).continuous.aestronglyMeasurable) v hv
    _ ≤ Filter.atTop.liminf
        (fun n => (C : ℝ≥0∞) * eLpNorm (fderiv ℝ (vₙ n)) 2 volume) :=
      Filter.liminf_le_liminf (Filter.Eventually.of_forall fun n => hC _ (hs n) (hc n))
    _ = _ := hscaled.liminf_eq

/-- A fixed unit bump rescaled to radius n+1, so derivative estimates
can use the same fixed bump at every scale. -/
noncomputable def wholeSpaceThreeCutoff (n : ℕ) (x : Space) : ℝ :=
  let b : ContDiffBump (0 : Space) := ⟨1, 2, by norm_num, by norm_num⟩
  b (((n : ℝ) + 1)⁻¹ • x)

set_option maxHeartbeats 1000000 in
theorem wholeSpaceThree_cutoff_approximation {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (v : Space → F) (hv : ContDiff ℝ 1 v) :
    (∀ n, ContDiff ℝ 1 (fun x => wholeSpaceThreeCutoff n x • v x)) ∧
    (∀ n, HasCompactSupport (fun x => wholeSpaceThreeCutoff n x • v x)) ∧
    ∀ x, (fun n => wholeSpaceThreeCutoff n x • v x) =ᶠ[Filter.atTop] fun _ => v x := by
  let b : ContDiffBump (0 : Space) := ⟨1, 2, by norm_num, by norm_num⟩
  have rad (n : ℕ) : 0 < (n : ℝ) + 1 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro n
    change ContDiff ℝ 1 (fun x => b (((n : ℝ) + 1)⁻¹ • x) • v x)
    have hscale : ContDiff ℝ 1 (fun x : Space => ((n : ℝ) + 1)⁻¹ • x) :=
      by fun_prop
    have hb : ContDiff ℝ 1 (b : Space → ℝ) := b.contDiff
    exact (hb.comp hscale).smul hv
  · intro n
    change HasCompactSupport (fun x => b (((n : ℝ) + 1)⁻¹ • x) • v x)
    exact (b.hasCompactSupport.comp_smul (inv_ne_zero (rad n).ne')).smul_right
  · intro x
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hx : ‖x‖ ≤ (n : ℝ) + 1 := by
      have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hball : ((n : ℝ) + 1)⁻¹ • x ∈ Metric.closedBall (0 : Space) b.rIn := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (rad n))]
      change ((n : ℝ) + 1)⁻¹ * ‖x‖ ≤ 1
      rw [← div_eq_inv_mul]
      exact (div_le_iff₀ (rad n)).mpr (by simpa using hx)
    change b (((n : ℝ) + 1)⁻¹ • x) • v x = v x
    rw [b.one_of_mem_closedBall hball, one_smul]

set_option maxHeartbeats 1000000 in
/-- The spatial derivative of the rescaled cutoff has a uniform inverse-radius bound. -/
theorem wholeSpaceThree_cutoff_fderiv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x : Space),
      ‖fderiv ℝ (wholeSpaceThreeCutoff n) x‖ ≤ C / ((n : ℝ) + 1) := by
  let b : ContDiffBump (0 : Space) := ⟨1, 2, by norm_num, by norm_num⟩
  let db := fderiv ℝ (b : Space → ℝ)
  have hb : ContDiff ℝ 1 (b : Space → ℝ) := b.contDiff
  have hc : Continuous db := hb.continuous_fderiv (by norm_num)
  have hcomp : HasCompactSupport db := b.hasCompactSupport.fderiv (𝕜 := ℝ)
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hc.continuousOn
  have hbound (y : Space) : ‖db y‖ ≤ max C 0 := by
    by_cases hy : y ∈ tsupport db
    · exact (hC y hy).trans (le_max_left _ _)
    · have hzero : db y = 0 := by
        by_contra hn
        exact hy (subset_closure hn)
      simp [hzero]
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro n x
  let a : ℝ := ((n : ℝ) + 1)⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  let S : Space →L[ℝ] Space := a • ContinuousLinearMap.id ℝ Space
  have hderiv : fderiv ℝ (wholeSpaceThreeCutoff n) x = a • db (a • x) := by
    change fderiv ℝ ((b : Space → ℝ) ∘ S) x = _
    rw [fderiv_comp x (hb.differentiable one_ne_zero (S x))
      S.differentiableAt, S.fderiv]
    ext y
    simp [S, db]
  rw [hderiv, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  simpa [a, div_eq_mul_inv, mul_comm] using
    mul_le_mul_of_nonneg_left (hbound (a • x)) ha.le

/-- The derivative of the truncated velocity is controlled by the original
derivative and an inverse-radius multiple of the original velocity. -/
theorem wholeSpaceThree_cutoff_velocity_fderiv_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Space → F), ContDiff ℝ 1 v →
      ∀ (n : ℕ) (x : Space),
      ‖fderiv ℝ (fun y => wholeSpaceThreeCutoff n y • v y) x‖ ≤
        ‖fderiv ℝ v x‖ + (C / ((n : ℝ) + 1)) * ‖v x‖ := by
  obtain ⟨C, hC, hcut⟩ := wholeSpaceThree_cutoff_fderiv_bound
  refine ⟨C, hC, ?_⟩
  intro v hv n x
  let b : ContDiffBump (0 : Space) := ⟨1, 2, by norm_num, by norm_num⟩
  let c := wholeSpaceThreeCutoff n
  have hc : ContDiff ℝ 1 c := by
    change ContDiff ℝ 1 (fun y : Space => b (((n : ℝ) + 1)⁻¹ • y))
    have hb : ContDiff ℝ 1 (b : Space → ℝ) := b.contDiff
    have hscale : ContDiff ℝ 1 (fun y : Space => ((n : ℝ) + 1)⁻¹ • y) := by fun_prop
    exact hb.comp hscale
  have hn : 0 ≤ c x := b.nonneg
  have hle : c x ≤ 1 := b.le_one
  change ‖fderiv ℝ (c • v) x‖ ≤ _
  rw [fderiv_smul (hc.differentiable one_ne_zero x) (hv.differentiable one_ne_zero x)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hn, ContinuousLinearMap.norm_smulRight_apply]
  exact add_le_add (by simpa using mul_le_mul_of_nonneg_right hle (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (hcut n x) (norm_nonneg _))

/-- Minkowski's inequality bounds the derivative seminorm of the truncated
velocity by that of the original field plus an inverse-radius L² error. -/
theorem wholeSpaceThree_cutoff_velocity_eLpNorm_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Space → F), ContDiff ℝ 1 v → ∀ n : ℕ,
      eLpNorm (fderiv ℝ (fun x => wholeSpaceThreeCutoff n x • v x)) 2 volume ≤
        eLpNorm (fderiv ℝ v) 2 volume +
          ENNReal.ofReal (C / ((n : ℝ) + 1)) * eLpNorm v 2 volume := by
  obtain ⟨C, hC, hcut⟩ := wholeSpaceThree_cutoff_velocity_fderiv_bound (F := F)
  refine ⟨C, hC, ?_⟩
  intro v hv n
  let a := C / ((n : ℝ) + 1)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  let F : Space → ℝ := fun x => ‖fderiv ℝ v x‖
  let G : Space → ℝ := fun x => ‖v x‖
  have hF : Continuous F := (hv.continuous_fderiv (by norm_num)).norm
  have hG : Continuous G := hv.continuous.norm
  have hsmul : Continuous (a • G) := hG.const_smul a
  calc
    _ ≤ eLpNorm (F + a • G) 2 volume :=
      eLpNorm_mono_ae_real (Filter.Eventually.of_forall (hcut v hv n))
    _ ≤ eLpNorm F 2 volume + eLpNorm (a • G) 2 volume :=
      eLpNorm_add_le hF.aestronglyMeasurable hsmul.aestronglyMeasurable (by norm_num)
    _ = _ := by
      rw [eLpNorm_const_smul]
      change eLpNorm (fun x => ‖fderiv ℝ v x‖) 2 volume +
        ‖a‖ₑ * eLpNorm (fun x => ‖v x‖) 2 volume = _
      rw [eLpNorm_norm, eLpNorm_norm, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg ha]

/-- The homogeneous L⁶ estimate for classical whole-space 3D velocity
slices with finite kinetic energy. The cutoff error vanishes in L². -/
theorem wholeSpaceThree_L6_of_finite_energy {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] :
    ∃ K : ℝ≥0, ∀ v : Space → F, ContDiff ℝ 1 v →
      eLpNorm v 2 volume ≠ ∞ →
      eLpNorm v 6 volume ≤ K * eLpNorm (fderiv ℝ v) 2 volume := by
  obtain ⟨K, hK⟩ := wholeSpaceThree_compactSupport_L6 (F := F)
  obtain ⟨C, _, hC⟩ := wholeSpaceThree_cutoff_velocity_eLpNorm_bound (F := F)
  refine ⟨K, ?_⟩
  intro v hv hfinite
  let vₙ (n : ℕ) (x : Space) := wholeSpaceThreeCutoff n x • v x
  obtain ⟨hs, hc, hpt⟩ := wholeSpaceThree_cutoff_approximation v hv
  have ha : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (C / ((n : ℝ) + 1)))
      Filter.atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_const_div_atTop_nhds_zero_nat C).comp (Filter.tendsto_add_atTop_nat 1))
    change Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (C / ((n + 1 : ℕ) : ℝ)))
      Filter.atTop (𝓝 (ENNReal.ofReal 0)) at h
    simpa only [ENNReal.ofReal_zero, Nat.cast_add, Nat.cast_one] using h
  have he : Filter.Tendsto
      (fun n : ℕ => ENNReal.ofReal (C / ((n : ℝ) + 1)) * eLpNorm v 2 volume)
      Filter.atTop (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const ha (Or.inr hfinite)
  have hb : Filter.Tendsto (fun n : ℕ => (K : ℝ≥0∞) *
      (eLpNorm (fderiv ℝ v) 2 volume +
        ENNReal.ofReal (C / ((n : ℝ) + 1)) * eLpNorm v 2 volume))
      Filter.atTop (𝓝 ((K : ℝ≥0∞) * eLpNorm (fderiv ℝ v) 2 volume)) := by
    apply (ENNReal.continuous_const_mul ENNReal.coe_ne_top).continuousAt.tendsto.comp
    simpa only [add_zero] using Filter.Tendsto.add tendsto_const_nhds he
  calc
    _ ≤ Filter.atTop.liminf (fun n => eLpNorm (vₙ n) 6 volume) :=
      Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (hs n).continuous.aestronglyMeasurable) v
        (Filter.Eventually.of_forall fun x => tendsto_const_nhds.congr' (hpt x).symm)
    _ ≤ Filter.atTop.liminf (fun n : ℕ => (K : ℝ≥0∞) *
        (eLpNorm (fderiv ℝ v) 2 volume +
          ENNReal.ofReal (C / ((n : ℝ) + 1)) * eLpNorm v 2 volume)) :=
      Filter.liminf_le_liminf (Filter.Eventually.of_forall fun n =>
        (hK (vₙ n) (hs n) (hc n)).trans (mul_le_mul_of_nonneg_left (hC v hv n) bot_le))
    _ = _ := hb.liminf_eq

/-- Transfer the whole-space Fourier budget to the L⁴ in time, L⁶ in space
Serrin integral. The physical-slice hypothesis identifies the norm of the
classical derivative with its enstrophy bound. -/
theorem wholeSpaceThree_serrin_of_fourier_budget
    (v : ℝ → Space → Space) (u : ℝ → PhysicalH1) (T : ℝ)
    (hslice : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioo 0 T)),
      ContDiff ℝ 1 (v t) ∧ eLpNorm (v t) 2 volume ≠ ∞ ∧
        eLpNorm (fderiv ℝ (v t)) 2 volume ^ 2 ≤
          ENNReal.ofReal (physicalH1Enstrophy (u t)))
    (hbudget : (∫⁻ t in Set.Ioo 0 T,
      (∫⁻ ξ : Space, ENNReal.ofReal (‖ξ‖ ^ 2) *
        ENNReal.ofReal (‖(𝓕 (complexifyL2 (physicalH1Velocity (u t))) : ComplexL2) ξ‖ ^ 2)) ^ 2) < ∞) :
    (∫⁻ t in Set.Ioo 0 T, eLpNorm (v t) 6 volume ^ 4) < ∞ := by
  obtain ⟨K, hK⟩ := wholeSpaceThree_L6_of_finite_energy (F := Space)
  have henne : (∫⁻ t in Set.Ioo 0 T, ENNReal.ofReal (physicalH1Enstrophy (u t)) ^ 2) < ∞ := by
    rw [wholeSpaceThree_enstrophy_time_budget]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hbudget
  have hcmp :
      (∫⁻ t in Set.Ioo 0 T, eLpNorm (v t) 6 volume ^ 4) ≤
        ∫⁻ t in Set.Ioo 0 T, (K : ℝ≥0∞) ^ 4 *
          ENNReal.ofReal (physicalH1Enstrophy (u t)) ^ 2 := by
    apply lintegral_mono_ae
    filter_upwards [hslice] with t ht
    calc
      _ ≤ ((K : ℝ≥0∞) * eLpNorm (fderiv ℝ (v t)) 2 volume) ^ 4 :=
        pow_le_pow_left' (hK (v t) ht.1 ht.2.1) 4
      _ = (K : ℝ≥0∞) ^ 4 * (eLpNorm (fderiv ℝ (v t)) 2 volume ^ 2) ^ 2 := by
        rw [mul_pow, ← pow_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left' ht.2.2 2) bot_le
  apply hcmp.trans_lt
  rw [lintegral_const_mul' _ _ (ENNReal.pow_lt_top ENNReal.coe_lt_top).ne]
  exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) henne

/-- The operator norm is bounded by the square sum of the coordinate
derivatives in an orthonormal frame. -/
theorem wholeSpaceThree_opNorm_sq_le_columns {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : OrthonormalBasis (Fin 3) ℝ Space) (D : Space →L[ℝ] F) :
    ‖D‖ ^ 2 ≤ ∑ j : Fin 3, ‖D (b j)‖ ^ 2 := by
  let S : ℝ := ∑ j : Fin 3, ‖D (b j)‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsqrt : (Real.sqrt S) ^ 2 = S := Real.sq_sqrt hS
  have hnorm : ‖D‖ ≤ Real.sqrt S := by
    apply D.opNorm_le_bound (Real.sqrt_nonneg _)
    intro x
    have hsum : D x = ∑ j : Fin 3, b.repr x j • D (b j) := by
      nth_rw 1 [← b.sum_repr x, map_sum]
      simp only [map_smul]
    have htri : ‖D x‖ ≤ ∑ j : Fin 3, ‖b.repr x j‖ * ‖D (b j)‖ := by
      rw [hsum]
      simpa only [norm_smul] using
        norm_sum_le (s := Finset.univ) (fun j : Fin 3 => b.repr x j • D (b j))
    have hcoef : (∑ j : Fin 3, ‖b.repr x j‖ ^ 2) = ‖x‖ ^ 2 := by
      rw [← EuclideanSpace.norm_sq_eq, b.repr.norm_map]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j : Fin 3 => ‖b.repr x j‖) (fun j => ‖D (b j)‖)
    rw [hcoef] at hcs
    have hsq : ‖D x‖ ^ 2 ≤ (Real.sqrt S * ‖x‖) ^ 2 := by
      rw [mul_pow, hsqrt, mul_comm S]
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq hsqrt

private theorem eLpNorm_two_sq_eq_lintegral_norm_sq {F : Type*}
    [NormedAddCommGroup F] (f : Space → F) :
    eLpNorm f 2 volume ^ 2 = ∫⁻ x : Space, ENNReal.ofReal (‖f x‖ ^ 2) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)]
  norm_num only [ENNReal.toReal_ofNat]
  simp_rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- Integrating the orthonormal-column inequality bounds the square of the
classical derivative L² norm by the sum of column L² norms squared. -/
theorem wholeSpaceThree_fderiv_L2_sq_le_columns {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : OrthonormalBasis (Fin 3) ℝ Space) (v : Space → F) (hv : ContDiff ℝ 1 v) :
    eLpNorm (fderiv ℝ v) 2 volume ^ 2 ≤
      ∑ j : Fin 3, eLpNorm (fun x => fderiv ℝ v x (b j)) 2 volume ^ 2 := by
  have hc : Continuous (fderiv ℝ v) := hv.continuous_fderiv (by norm_num)
  simp_rw [eLpNorm_two_sq_eq_lintegral_norm_sq]
  rw [← lintegral_finsetSum]
  · apply lintegral_mono
    intro x
    change ENNReal.ofReal (‖fderiv ℝ v x‖ ^ 2) ≤
      ∑ j : Fin 3, ENNReal.ofReal (‖fderiv ℝ v x (b j)‖ ^ 2)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (wholeSpaceThree_opNorm_sq_le_columns b (fderiv ℝ v x))
  · intro j _
    exact (ENNReal.continuous_ofReal.comp (((hc.clm_apply continuous_const).norm).pow 2)).measurable

/-- If the classical derivative columns represent the native weak gradient,
the physical enstrophy controls the classical derivative seminorm. -/
theorem wholeSpaceThree_fderiv_L2_sq_le_enstrophy
    (b : OrthonormalBasis (Fin 3) ℝ Space) (v : Space → Space) (u : PhysicalH1)
    (hv : ContDiff ℝ 1 v)
    (hgrad : ∀ j : Fin 3, (fun x => fderiv ℝ v x (b j)) =ᵐ[volume]
      (physicalH1Gradient j u : Space → Space)) :
    eLpNorm (fderiv ℝ v) 2 volume ^ 2 ≤ ENNReal.ofReal (physicalH1Enstrophy u) := by
  refine (wholeSpaceThree_fderiv_L2_sq_le_columns b v hv).trans_eq ?_
  unfold physicalH1Enstrophy
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  apply Finset.sum_congr rfl
  intro j _
  rw [eLpNorm_congr_ae (hgrad j), ENNReal.ofReal_pow (norm_nonneg _), Lp.norm_def,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (physicalH1Gradient j u))]

/-- Apply the Fourier-to-Serrin comparison directly to classical velocity
slices represented by the native H¹ bundles. -/
theorem wholeSpaceThree_serrin_of_native_fourier_budget
    (b : OrthonormalBasis (Fin 3) ℝ Space)
    (v : ℝ → Space → Space) (u : ℝ → PhysicalH1) (T : ℝ)
    (hslice : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioo 0 T)),
      ContDiff ℝ 1 (v t) ∧ v t =ᵐ[volume] (physicalH1Velocity (u t) : Space → Space) ∧
        ∀ j : Fin 3, (fun x => fderiv ℝ (v t) x (b j)) =ᵐ[volume]
          (physicalH1Gradient j (u t) : Space → Space))
    (hbudget : (∫⁻ t in Set.Ioo 0 T,
      (∫⁻ ξ : Space, ENNReal.ofReal (‖ξ‖ ^ 2) *
        ENNReal.ofReal (‖(𝓕 (complexifyL2 (physicalH1Velocity (u t))) : ComplexL2) ξ‖ ^ 2)) ^ 2) < ∞) :
    (∫⁻ t in Set.Ioo 0 T, eLpNorm (v t) 6 volume ^ 4) < ∞ := by
  apply wholeSpaceThree_serrin_of_fourier_budget v u T _ hbudget
  filter_upwards [hslice] with t ht
  refine ⟨ht.1, ?_, wholeSpaceThree_fderiv_L2_sq_le_enstrophy b (v t) (u t) ht.1 ht.2.2⟩
  rw [eLpNorm_congr_ae ht.2.1]
  exact Lp.eLpNorm_ne_top (physicalH1Velocity (u t))

/-- A classical finite-energy slice with L² coordinate derivatives
determines a native H¹ state with exactly those weak derivatives. -/
theorem wholeSpaceThree_exists_nativeH1
    (v : Space → Space) (hv : ContDiff ℝ 1 v) (hvL2 : MemLp v 2 volume)
    (hdL2 : ∀ j : Fin 3, MemLp (fun x => fderiv ℝ v x (coordinateVector j)) 2 volume) :
    ∃ u : PhysicalH1, v =ᵐ[volume] (physicalH1Velocity u : Space → Space) ∧
      ∀ j : Fin 3, (fun x => fderiv ℝ v x (coordinateVector j)) =ᵐ[volume]
        (physicalH1Gradient j u : Space → Space) := by
  let V := hvL2.toLp v
  let G (j : Fin 3) := (hdL2 j).toLp (fun x => fderiv ℝ v x (coordinateVector j))
  have hV : (V : Space → Space) =ᵐ[volume] v := hvL2.coeFn_toLp
  have hG (j : Fin 3) : (G j : Space → Space) =ᵐ[volume]
      (fun x => fderiv ℝ v x (coordinateVector j)) := (hdL2 j).coeFn_toLp
  have hweak : SpatialWeakGradient V G := by
    intro j ψ hψ hcompact
    let e := coordinateVector j
    have hcψ : Continuous (fun x => fderiv ℝ ψ x e) :=
      (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hcv : Continuous (fun x => fderiv ℝ v x e) :=
      (hv.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hdc : HasCompactSupport (fun x => fderiv ℝ ψ x e) :=
      hcompact.fderiv_apply ℝ e
    have hleft : Integrable (fun x => fderiv ℝ ψ x e • v x) volume :=
      (hcψ.smul hv.continuous).integrable_of_hasCompactSupport hdc.smul_right
    have hright : Integrable (fun x => ψ x • fderiv ℝ v x e) volume :=
      (hψ.continuous.smul hcv).integrable_of_hasCompactSupport hcompact.smul_right
    have hprod : Integrable (fun x => ψ x • v x) volume :=
      (hψ.continuous.smul hv.continuous).integrable_of_hasCompactSupport hcompact.smul_right
    have hparts := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable hleft hright hprod
      (fun x _ => hψ.differentiable (by simp) x)
      (fun x _ => hv.differentiable one_ne_zero x)
    change (∫ x, fderiv ℝ ψ x e • V x) = -(∫ x, ψ x • G j x)
    calc
      _ = ∫ x, fderiv ℝ ψ x e • v x := by
        apply integral_congr_ae
        filter_upwards [hV] with x hx
        rw [hx]
      _ = -(∫ x, ψ x • fderiv ℝ v x e) := by
        simpa only [neg_neg] using congrArg Neg.neg hparts.symm
      _ = _ := by
        congr 1
        apply integral_congr_ae
        filter_upwards [hG j] with x hx
        rw [hx]
  refine ⟨physicalH1OfWeakGradient V G hweak, hV.symm, ?_⟩
  intro j
  exact (hG j).symm

/-- A native H¹ representative of a classical velocity has the classical
directional derivatives whenever those derivatives lie in L². -/
theorem wholeSpaceThree_native_gradient_of_classical_velocity
    (v : Space → Space) (u : PhysicalH1) (hv : ContDiff ℝ 1 v)
    (hvel : v =ᵐ[volume] (physicalH1Velocity u : Space → Space))
    (hdL2 : ∀ j : Fin 3, MemLp (fun x => fderiv ℝ v x (coordinateVector j)) 2 volume) :
    ∀ j : Fin 3, (fun x => fderiv ℝ v x (coordinateVector j)) =ᵐ[volume]
      (physicalH1Gradient j u : Space → Space) := by
  have hvL2 : MemLp v 2 volume := (Lp.memLp (physicalH1Velocity u)).ae_eq hvel.symm
  obtain ⟨w, hw, hd⟩ := wholeSpaceThree_exists_nativeH1 v hv hvL2 hdL2
  have heq : w = u := physicalH1Velocity_injective (Lp.ext (hw.symm.trans hvel))
  simpa only [heq] using hd

/-- On a classical time window, the spatial L² derivative assumptions
identify the native Fourier budget with the Serrin comparison input. -/
theorem wholeSpaceThree_serrin_of_classical_native_budget
    (v : ℝ → Space → Space) (u : ℝ → PhysicalH1) (T : ℝ)
    (hslice : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioo 0 T)),
      ContDiff ℝ 1 (v t) ∧ v t =ᵐ[volume] (physicalH1Velocity (u t) : Space → Space) ∧
        ∀ j : Fin 3, MemLp (fun x => fderiv ℝ (v t) x (coordinateVector j)) 2 volume)
    (hbudget : (∫⁻ t in Set.Ioo 0 T,
      (∫⁻ ξ : Space, ENNReal.ofReal (‖ξ‖ ^ 2) *
        ENNReal.ofReal (‖(𝓕 (complexifyL2 (physicalH1Velocity (u t))) : ComplexL2) ξ‖ ^ 2)) ^ 2) < ∞) :
    (∫⁻ t in Set.Ioo 0 T, eLpNorm (v t) 6 volume ^ 4) < ∞ := by
  apply wholeSpaceThree_serrin_of_native_fourier_budget (EuclideanSpace.basisFun (Fin 3) ℝ)
    v u T _ hbudget
  filter_upwards [hslice] with t ht
  refine ⟨ht.1, ht.2.1, ?_⟩
  intro j
  simpa only [EuclideanSpace.basisFun_apply, coordinateVector] using
    wholeSpaceThree_native_gradient_of_classical_velocity (v t) (u t) ht.1 ht.2.1 ht.2.2 j

/-- A reciprocal lower bound at a right endpoint forces infinite
Serrin budget. A quantitative PDE restart estimate can supply this
lower bound on a finite maximal front. -/
theorem wholeSpaceThree_serrin_diverges_of_reciprocal
    (T : ℝ) (hT : 0 < T) (c : ℝ≥0∞) (hc : c ≠ 0)
    (density : ℝ → ℝ≥0∞)
    (hbound : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioo 0 T)),
      c * ENNReal.ofReal ((T - t)⁻¹) ≤ density t) :
    (∫⁻ t in Set.Ioo 0 T, density t) = ∞ := by
  let μ := (volume : Measure ℝ).restrict (Set.Ioo 0 T)
  have hsing : (∫⁻ t, ENNReal.ofReal ((T - t)⁻¹) ∂μ) = ∞ := by
    by_contra hfin
    have hm : AEStronglyMeasurable (fun t : ℝ => (T - t)⁻¹) μ :=
      ((continuous_const.sub continuous_id).measurable.inv).aestronglyMeasurable
    have hn : ∀ᵐ t ∂μ, 0 ≤ (T - t)⁻¹ := by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := T))]
        with t ht
      exact inv_nonneg.mpr (sub_nonneg.mpr ht.2.le)
    have hi := (lintegral_ofReal_ne_top_iff_integrable hm hn).mp hfin
    have hneg : IntegrableOn (fun t : ℝ => (t - T)⁻¹) (Set.Ioo 0 T) volume := by
      have h := hi.neg
      change Integrable (fun t : ℝ => -((T-t)⁻¹)) μ at h
      change Integrable (fun t : ℝ => (t - T)⁻¹) μ
      convert h using 1
      funext t
      rw [← neg_sub T t, inv_neg]
    have hioc : IntegrableOn (fun t : ℝ => (t - T)⁻¹) (Set.Ioc 0 T) volume := by
      simpa only [IntegrableOn, restrict_Ioo_eq_restrict_Ioc] using hneg
    have hI := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hioc
    rcases intervalIntegrable_sub_inv_iff.mp hI with h | h
    · exact hT.ne h
    · exact h (by simp [hT.le])
  have hmul : (∫⁻ t, c * ENNReal.ofReal ((T - t)⁻¹) ∂μ) = ∞ := by
    have hm : Measurable (fun t : ℝ => ENNReal.ofReal ((T - t)⁻¹)) :=
      ((continuous_const.sub continuous_id).measurable.inv).ennreal_ofReal
    rw [lintegral_const_mul c hm, hsing, ENNReal.mul_top hc]
  exact top_unique (hmul.symm.trans_le (lintegral_mono_ae hbound))

/-- A positive product lower bound on the remaining lifetime and the
Serrin density excludes a finite budget on the front. -/
theorem wholeSpaceThree_no_finite_serrin_of_restart_bound
    (T c : ℝ) (hT : 0 < T) (hc : 0 < c) (density : ℝ → ℝ)
    (hrestart : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioo 0 T)),
      c ≤ density t * (T - t)) :
    ¬ ((∫⁻ t in Set.Ioo 0 T, ENNReal.ofReal (density t)) < ∞) := by
  have hc' : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hinf := wholeSpaceThree_serrin_diverges_of_reciprocal
    T hT (ENNReal.ofReal c) hc' (fun t => ENNReal.ofReal (density t)) (by
      filter_upwards [hrestart, ae_restrict_mem (μ := volume)
        (measurableSet_Ioo (a := 0) (b := T))] with t hprod ht
      have hgap : 0 < T - t := sub_pos.mpr ht.2
      rw [← ENNReal.ofReal_mul hc.le, ← div_eq_mul_inv]
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hgap).mpr hprod))
  rw [hinf]
  exact lt_irrefl _

/-- A quantitative H¹ restart bound forces divergence of the native
whole-space Fourier budget at a finite endpoint. -/
theorem wholeSpaceThree_no_finite_fourier_of_enstrophy_restart
    (u : ℝ → PhysicalH1) (T c : ℝ) (hT : 0 < T) (hc : 0 < c)
    (hrestart : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioo 0 T)),
      c ≤ physicalH1Enstrophy (u t) ^ 2 * (T - t)) :
    ¬ ((∫⁻ t in Set.Ioo 0 T,
      (∫⁻ ξ : Space, ENNReal.ofReal (‖ξ‖ ^ 2) *
        ENNReal.ofReal (‖(𝓕 (complexifyL2 (physicalH1Velocity (u t))) : ComplexL2) ξ‖ ^ 2)) ^ 2) < ∞) := by
  intro hbudget
  apply wholeSpaceThree_no_finite_serrin_of_restart_bound
    T c hT hc (fun t => physicalH1Enstrophy (u t) ^ 2) hrestart
  simp_rw [ENNReal.ofReal_pow (physicalH1Enstrophy_nonneg _)]
  rw [wholeSpaceThree_enstrophy_time_budget]
  exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hbudget

/-- A cubic enstrophy inequality gives a logarithmic bound controlled by
the squared-enstrophy time budget. This scalar step applies to any compact
interval within a classical front. -/
theorem log_enstrophy_le_integral_of_cubic
    {Y D : ℝ → ℝ} {a b k : ℝ} (hab : a ≤ b) (hk : 0 ≤ k)
    (hy : ContinuousOn Y (Set.Icc a b)) (hd : ContinuousOn D (Set.Icc a b))
    (hn : ∀ t ∈ Set.Icc a b, 0 ≤ Y t)
    (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt Y (D t) t)
    (hcubic : ∀ t ∈ Set.Ioo a b, D t ≤ k * Y t ^ 3) :
    Real.log (Y b + 1) - Real.log (Y a + 1) ≤
      k * (∫ t in a..b, Y t ^ 2) := by
  have hp (t) (ht : t ∈ Set.Icc a b) : 0 < Y t + 1 := by linarith [hn t ht]
  have hy1 : ContinuousOn (fun t => Y t + 1) (Set.Icc a b) := hy.add continuousOn_const
  have hlog : ContinuousOn (fun t => Real.log (Y t + 1)) (Set.Icc a b) :=
    hy1.log fun t ht => (hp t ht).ne'
  have hratio : ContinuousOn (fun t => D t / (Y t + 1)) (Set.Icc a b) :=
    hd.div hy1 fun t ht => (hp t ht).ne'
  have hi : IntervalIntegrable (fun t => D t / (Y t + 1)) volume a b :=
    hratio.intervalIntegrable_of_Icc hab
  have hs : IntervalIntegrable (fun t => k * Y t ^ 2) volume a b :=
    (continuousOn_const.mul (hy.pow 2)).intervalIntegrable_of_Icc hab
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hlog
    (fun t ht => ((hderiv t ht).add_const 1).log (hp t ⟨ht.1.le, ht.2.le⟩).ne') hi
  rw [← hFTC, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on_of_le_Ioo hab hi hs
  intro t ht
  apply (div_le_iff₀ (hp t ⟨ht.1.le, ht.2.le⟩)).mpr
  calc
    D t ≤ k * Y t ^ 3 := hcubic t ht
    _ ≤ k * Y t ^ 2 * (Y t + 1) := by
      nlinarith [mul_nonneg hk (sq_nonneg (Y t))]

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_enstrophy_eq_fourier_lintegral
#print axioms Mejor.Fourierman.wholeSpaceThree_enstrophy_time_budget
#print axioms Mejor.Fourierman.wholeSpaceThree_compactSupport_L6
#print axioms Mejor.Fourierman.wholeSpaceThree_L6_of_compact_approximation
#print axioms Mejor.Fourierman.wholeSpaceThree_cutoff_approximation
#print axioms Mejor.Fourierman.wholeSpaceThree_cutoff_fderiv_bound
#print axioms Mejor.Fourierman.wholeSpaceThree_cutoff_velocity_fderiv_bound
#print axioms Mejor.Fourierman.wholeSpaceThree_cutoff_velocity_eLpNorm_bound
#print axioms Mejor.Fourierman.wholeSpaceThree_L6_of_finite_energy
#print axioms Mejor.Fourierman.wholeSpaceThree_serrin_of_fourier_budget
#print axioms Mejor.Fourierman.wholeSpaceThree_opNorm_sq_le_columns
#print axioms Mejor.Fourierman.wholeSpaceThree_fderiv_L2_sq_le_columns
#print axioms Mejor.Fourierman.wholeSpaceThree_fderiv_L2_sq_le_enstrophy
#print axioms Mejor.Fourierman.wholeSpaceThree_serrin_of_native_fourier_budget
#print axioms Mejor.Fourierman.wholeSpaceThree_exists_nativeH1
#print axioms Mejor.Fourierman.wholeSpaceThree_native_gradient_of_classical_velocity
#print axioms Mejor.Fourierman.wholeSpaceThree_serrin_of_classical_native_budget
#print axioms Mejor.Fourierman.wholeSpaceThree_serrin_diverges_of_reciprocal
#print axioms Mejor.Fourierman.wholeSpaceThree_no_finite_serrin_of_restart_bound
#print axioms Mejor.Fourierman.wholeSpaceThree_no_finite_fourier_of_enstrophy_restart
#print axioms Mejor.Fourierman.log_enstrophy_le_integral_of_cubic

namespace Mejor.Fourierman

open MeasureTheory

/-- Finite squared enstrophy and the cubic differential inequality give
one bound on the entire preterminal interval. -/
theorem enstrophy_bounded_on_front_of_cubic
    {Y D : ℝ → ℝ} {a T k : ℝ} (hk : 0 ≤ k)
    (hy : ContinuousOn Y (Set.Ico a T)) (hd : ContinuousOn D (Set.Ico a T))
    (hn : ∀ t ∈ Set.Ico a T, 0 ≤ Y t)
    (hderiv : ∀ t ∈ Set.Ioo a T, HasDerivAt Y (D t) t)
    (hcubic : ∀ t ∈ Set.Ioo a T, D t ≤ k * Y t ^ 3)
    (hbudget : IntegrableOn (fun t => Y t ^ 2) (Set.Ioo a T) volume) :
    ∀ b ∈ Set.Ico a T, Y b ≤
      Real.exp (Real.log (Y a + 1) + k * (∫ t in Set.Ioo a T, Y t ^ 2)) - 1 := by
  intro b hb
  have hsub : Set.Icc a b ⊆ Set.Ico a T := fun _ h => ⟨h.1, h.2.trans_lt hb.2⟩
  have hoo : Set.Ioo a b ⊆ Set.Ioo a T := fun _ h => ⟨h.1, h.2.trans hb.2⟩
  have hlog := log_enstrophy_le_integral_of_cubic hb.1 hk (hy.mono hsub) (hd.mono hsub)
    (fun t ht => hn t (hsub ht)) (fun t ht => hderiv t (hoo ht)) (fun t ht => hcubic t (hoo ht))
  have hmono : (∫ t in a..b, Y t ^ 2) ≤ ∫ t in Set.Ioo a T, Y t ^ 2 := by
    rw [intervalIntegral.integral_of_le hb.1, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_set hbudget (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall fun _ h => hoo h)
  have he := Real.exp_le_exp.mpr (show Real.log (Y b + 1) ≤
      Real.log (Y a + 1) + k * (∫ t in Set.Ioo a T, Y t ^ 2) by
    linarith [mul_le_mul_of_nonneg_left hmono hk])
  rw [Real.exp_log (by linarith [hn b hb])] at he
  linarith

end Mejor.Fourierman

#print axioms Mejor.Fourierman.enstrophy_bounded_on_front_of_cubic

namespace Mejor.Fourierman
open MeasureTheory FourierTransform
open MethbokeAddon.QuasiFeffermanA
open QFA.Endpoints.Agmon (ComplexL2)
open QFA.Endpoints.Representation QFA.LC001SpectralReduction
open scoped FourierTransform ENNReal

/-- Finite native Fourier budget supplies the integrable squared enstrophy
needed by the cubic estimate on a finite positive-time front. -/
theorem wholeSpaceThree_enstrophy_bounded_of_fourier_cubic
    (u : ℝ → PhysicalH1) (D : ℝ → ℝ) {a T k : ℝ}
    (ha : 0 ≤ a) (hk : 0 ≤ k)
    (hy : ContinuousOn (fun t => physicalH1Enstrophy (u t)) (Set.Ico a T))
    (hd : ContinuousOn D (Set.Ico a T))
    (hderiv : ∀ t ∈ Set.Ioo a T, HasDerivAt (fun s => physicalH1Enstrophy (u s)) (D t) t)
    (hcubic : ∀ t ∈ Set.Ioo a T, D t ≤ k * physicalH1Enstrophy (u t) ^ 3)
    (hbudget : (∫⁻ t in Set.Ioo 0 T,
      (∫⁻ ξ : Space, ENNReal.ofReal (‖ξ‖ ^ 2) *
        ENNReal.ofReal (‖(𝓕 (complexifyL2 (physicalH1Velocity (u t))) : ComplexL2) ξ‖ ^ 2)) ^ 2) < ∞) :
    ∃ B : ℝ, ∀ b ∈ Set.Ico a T, physicalH1Enstrophy (u b) ≤ B := by
  let Y := fun t => physicalH1Enstrophy (u t)
  have he : (∫⁻ t in Set.Ioo 0 T, ENNReal.ofReal (Y t) ^ 2) < ∞ := by
    change (∫⁻ t in Set.Ioo 0 T, ENNReal.ofReal (physicalH1Enstrophy (u t)) ^ 2) < ∞
    rw [wholeSpaceThree_enstrophy_time_budget]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hbudget
  have hsub : Set.Ioo a T ⊆ Set.Ioo 0 T := fun _ h => ⟨ha.trans_lt h.1, h.2⟩
  have hm : AEStronglyMeasurable (fun t => Y t ^ 2) (volume.restrict (Set.Ioo a T)) :=
    ((hy.pow 2).mono Set.Ioo_subset_Ico_self).aestronglyMeasurable measurableSet_Ioo
  have hi : IntegrableOn (fun t => Y t ^ 2) (Set.Ioo a T) volume := by
    apply (lintegral_ofReal_ne_top_iff_integrable hm
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)).mp
    change (∫⁻ t in Set.Ioo a T, ENNReal.ofReal (physicalH1Enstrophy (u t) ^ 2)) ≠ ∞
    simp_rw [ENNReal.ofReal_pow (physicalH1Enstrophy_nonneg _)]
    exact ((lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl).trans_lt he).ne
  exact ⟨_, enstrophy_bounded_on_front_of_cubic hk hy hd
    (fun t _ => physicalH1Enstrophy_nonneg (u t)) hderiv hcubic hi⟩

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_enstrophy_bounded_of_fourier_cubic

namespace Mejor.Fourierman

/-- Absorb the three-dimensional nonlinear power into viscosity. Here
`a` and `b` are the square roots of the gradient and Laplacian L² norms,
so `a^12` is cubed enstrophy and `b^4` is squared Laplacian norm. -/
theorem wholeSpaceThree_cubic_viscous_absorption
    {a b C ν : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 0 ≤ C) (hν : 0 < ν) :
    C * a ^ 3 * b ^ 3 ≤ ν * b ^ 4 + C ^ 4 / ν ^ 3 * a ^ 12 := by
  let w := C * a ^ 3 / ν
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hsplit : w * b ^ 3 ≤ b ^ 4 + w ^ 4 := by
    by_cases h : w ≤ b
    · have h₁ := mul_le_mul_of_nonneg_right h (pow_nonneg hb 3)
      calc
        _ ≤ b ^ 4 := by nlinarith only [h₁]
        _ ≤ _ := le_add_of_nonneg_right (pow_nonneg hw 4)
    · have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb (le_of_not_ge h) 3) hw
      calc
        _ ≤ w ^ 4 := by nlinarith only [h₁]
        _ ≤ _ := le_add_of_nonneg_left (pow_nonneg hb 4)
  have heq : ν * (w * b ^ 3) = C * a ^ 3 * b ^ 3 := by
    dsimp [w]
    field_simp
  have hcoef : ν * (b ^ 4 + w ^ 4) = ν * b ^ 4 + C ^ 4 / ν ^ 3 * a ^ 12 := by
    dsimp [w]
    field_simp
  exact heq ▸ hcoef ▸ mul_le_mul_of_nonneg_left hsplit hν.le

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_cubic_viscous_absorption

namespace Mejor.Fourierman
open MeasureTheory MethbokeAddon.QuasiFeffermanA
open QFA.Endpoints.Representation QFA.LC001SpectralReduction
open scoped ENNReal NNReal

/-- Hölder bounds the absolute enstrophy convection pairing by the product
of the L⁶ velocity, L³ derivative, and L² Laplacian seminorms. -/
theorem wholeSpaceThree_convection_pairing_L1
    (v : Space → Space) (D : Space → Space →L[ℝ] Space) (lap : Space → Space)
    (hv : Continuous v) (hD : Continuous D) (hlap : Continuous lap) :
    eLpNorm (fun x => inner ℝ (D x (v x)) (lap x)) 1 volume ≤
      eLpNorm D 3 volume * eLpNorm v 6 volume * eLpNorm lap 2 volume := by
  have h₃₆ : ENNReal.HolderTriple (3 : ℝ≥0∞) 6 2 := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (by simp [ENNReal.add_eq_top, ENNReal.inv_eq_top])
      (by simp [ENNReal.inv_eq_top])).mp
    rw [ENNReal.toReal_add (by simp [ENNReal.inv_eq_top]) (by simp [ENNReal.inv_eq_top])]
    norm_num⟩
  have h₂₂ : ENNReal.HolderTriple (2 : ℝ≥0∞) 2 1 := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (by simp [ENNReal.add_eq_top, ENNReal.inv_eq_top]) (by simp)).mp
    rw [ENNReal.toReal_add (by simp [ENNReal.inv_eq_top]) (by simp [ENNReal.inv_eq_top])]
    norm_num⟩
  have hc : Continuous (fun x => D x (v x)) := hD.clm_apply hv
  have hconv := eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm
    (μ := volume) (p := 3) (q := 6) (r := 2) (hpqr := h₃₆) hD.aestronglyMeasurable hv.aestronglyMeasurable
    (fun (A : Space →L[ℝ] Space) (y : Space) => A y) 1
    (Filter.Eventually.of_forall fun x => by
      simpa only [NNReal.coe_one, one_mul] using (D x).le_opNorm (v x))
  have hpair := eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm
    (μ := volume) (p := 2) (q := 2) (r := 1) (hpqr := h₂₂) hc.aestronglyMeasurable hlap.aestronglyMeasurable
    (inner ℝ) 1 (Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, NNReal.coe_one, one_mul] using
        abs_real_inner_le_norm (D x (v x)) (lap x))
  simp only [ENNReal.coe_one, one_mul] at hconv hpair
  exact hpair.trans (mul_le_mul_of_nonneg_right hconv bot_le)

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_convection_pairing_L1

namespace Mejor.Fourierman
open MeasureTheory MethbokeAddon.QuasiFeffermanA
open scoped ENNReal NNReal

/-- Interpolation between L² and L⁶ at L³, with the exact exponents
used for the whole-space convection estimate. -/
theorem wholeSpaceThree_eLpNorm_three_interpolate
    {F : Type*} [NormedAddCommGroup F] (f : Space → F)
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm f 3 volume ≤
      eLpNorm f 2 volume ^ (1 / 2 : ℝ) * eLpNorm f 6 volume ^ (1 / 2 : ℝ) := by
  let g : Space → ℝ := fun x => Real.sqrt ‖f x‖
  have hg : AEStronglyMeasurable g volume :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hf.norm
  have h₄₁₂ : ENNReal.HolderTriple (4 : ℝ≥0∞) 12 3 := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff'
      (by simp [ENNReal.add_eq_top, ENNReal.inv_eq_top]) (by simp [ENNReal.inv_eq_top])).mp
    rw [ENNReal.toReal_add (by simp [ENNReal.inv_eq_top]) (by simp [ENNReal.inv_eq_top])]
    norm_num⟩
  have hp := eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm
    (μ := volume) (p := 4) (q := 12) (r := 3) (hpqr := h₄₁₂)
    hg hg (fun x y : ℝ => x * y) 1
    (Filter.Eventually.of_forall fun x => by simp [norm_mul])
  simp only [ENNReal.coe_one, one_mul] at hp
  have hprod : (fun x => g x * g x) = fun x => ‖f x‖ := by
    funext x
    exact Real.mul_self_sqrt (norm_nonneg _)
  rw [hprod, eLpNorm_norm] at hp
  have h4 : eLpNorm g 4 volume = eLpNorm f 2 volume ^ (1 / 2 : ℝ) := by
    have hc : (4 : ℝ≥0∞) * ENNReal.ofReal (1 / 2 : ℝ) = 2 := by
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simp)).mp
      norm_num [ENNReal.toReal_mul, ENNReal.toReal_ofReal]
    simpa only [g, Real.sqrt_eq_rpow, hc] using
      (eLpNorm_norm_rpow (μ := volume) (p := 4) f (q := (1 / 2 : ℝ)) (by norm_num))
  have h12 : eLpNorm g 12 volume = eLpNorm f 6 volume ^ (1 / 2 : ℝ) := by
    have hc : (12 : ℝ≥0∞) * ENNReal.ofReal (1 / 2 : ℝ) = 6 := by
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simp)).mp
      norm_num [ENNReal.toReal_mul, ENNReal.toReal_ofReal]
    simpa only [g, Real.sqrt_eq_rpow, hc] using
      (eLpNorm_norm_rpow (μ := volume) (p := 12) f (q := (1 / 2 : ℝ)) (by norm_num))
  exact h4 ▸ h12 ▸ hp

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_eLpNorm_three_interpolate

namespace Mejor.Fourierman
open MeasureTheory MethbokeAddon.QuasiFeffermanA
open scoped ENNReal NNReal

/-- A square-integrable classical derivative has the L³ estimate needed
for convection, with its second derivative measured in L². -/
theorem wholeSpaceThree_derivative_L3 :
    ∃ K : ℝ≥0, ∀ v : Space → Space,
      ContDiff ℝ 1 (fderiv ℝ v) → eLpNorm (fderiv ℝ v) 2 volume ≠ ∞ →
      eLpNorm (fderiv ℝ v) 3 volume ≤
        eLpNorm (fderiv ℝ v) 2 volume ^ (1 / 2 : ℝ) *
          ((K : ℝ≥0∞) * eLpNorm (fderiv ℝ (fderiv ℝ v)) 2 volume) ^ (1 / 2 : ℝ) := by
  obtain ⟨K, hK⟩ := wholeSpaceThree_L6_of_finite_energy (F := Space →L[ℝ] Space)
  refine ⟨K, ?_⟩
  intro v hv hfinite
  refine (wholeSpaceThree_eLpNorm_three_interpolate (fderiv ℝ v)
    hv.continuous.aestronglyMeasurable).trans ?_
  exact mul_le_mul_of_nonneg_left
    (ENNReal.rpow_le_rpow (hK (fderiv ℝ v) hv hfinite) (by norm_num)) bot_le

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_derivative_L3

namespace Mejor.Fourierman
open MeasureTheory MethbokeAddon.QuasiFeffermanA
open scoped ENNReal BigOperators

/-- The L² Hessian operator norm is controlled by the sum of L² norms of
its coordinate entries. This isolates the mixed-derivative identity
needed to replace the sum by the Laplacian norm. -/
theorem wholeSpaceThree_hessian_L2_sq_le_entries
    (b : OrthonormalBasis (Fin 3) ℝ Space) (v : Space → Space)
    (hv : ContDiff ℝ 1 (fderiv ℝ v)) :
    eLpNorm (fderiv ℝ (fderiv ℝ v)) 2 volume ^ 2 ≤
      ∑ i : Fin 3, ∑ j : Fin 3,
        eLpNorm (fun x => fderiv ℝ (fderiv ℝ v) x (b i) (b j)) 2 volume ^ 2 := by
  let H := fderiv ℝ (fderiv ℝ v)
  have hc : Continuous H := hv.continuous_fderiv (by norm_num)
  refine (wholeSpaceThree_fderiv_L2_sq_le_columns b (fderiv ℝ v) hv).trans ?_
  apply Finset.sum_le_sum
  intro i _
  simp_rw [eLpNorm_two_sq_eq_lintegral_norm_sq]
  rw [← lintegral_finsetSum]
  · apply lintegral_mono
    intro x
    change ENNReal.ofReal (‖H x (b i)‖ ^ 2) ≤
      ∑ j : Fin 3, ENNReal.ofReal (‖H x (b i) (b j)‖ ^ 2)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (wholeSpaceThree_opNorm_sq_le_columns b (H x (b i)))
  · intro j _
    exact (ENNReal.continuous_ofReal.comp
      ((((hc.clm_apply continuous_const).clm_apply continuous_const).norm).pow 2)).measurable

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_hessian_L2_sq_le_entries

namespace Mejor.Fourierman
open scoped BigOperators

/-- At each Fourier frequency, the squared norms of all mixed second
derivative multipliers sum to the squared Laplacian multiplier norm. -/
theorem hessian_fourier_multiplier_sq_sum {ι F : Type*} [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (a : ι → ℝ) (z : F) :
    (∑ i, ∑ j, ‖(a i * a j) • z‖ ^ 2) =
      ‖(∑ i, a i ^ 2) • z‖ ^ 2 := by
  calc
    _ = ∑ i, ∑ j, (a i ^ 2 * a j ^ 2) * ‖z‖ ^ 2 := by
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    _ = (∑ i, a i ^ 2) * (∑ j, a j ^ 2) * ‖z‖ ^ 2 := by
      simp only [Finset.sum_mul, Finset.mul_sum, mul_comm (a _ ^ 2) (a _ ^ 2)]
    _ = _ := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← pow_two (∑ i, a i ^ 2)]

end Mejor.Fourierman

#print axioms Mejor.Fourierman.hessian_fourier_multiplier_sq_sum

namespace Mejor.Fourierman
open MeasureTheory FourierTransform MethbokeAddon.QuasiFeffermanA
open MethbokeAddon.QuasiFeffermanA.H1Fourier MethbokeAddon.QuasiFeffermanA.H1Spectral
open QFA.Endpoints.Agmon (ComplexL2 ComplexVector)
open QFA.Endpoints.Representation QFA.LC001SpectralReduction
open scoped FourierTransform BigOperators

/-- Plancherel identifies squared whole-space Laplacian norm with the
sum of all squared mixed-derivative norms for native L² witnesses. -/
theorem wholeSpaceThree_laplacian_norm_sq_eq_hessian
    (u : SpatialL2) (G : Fin 3 → SpatialL2) (H : Fin 3 → Fin 3 → SpatialL2)
    (hu : SpatialWeakGradient u G) (hG : ∀ i, SpatialWeakGradient (G i) (H i)) :
    (∑ i : Fin 3, ∑ j : Fin 3, ‖H i j‖ ^ 2) = ‖∑ i : Fin 3, H i i‖ ^ 2 := by
  let F (v : SpatialL2) := (𝓕 (complexifyL2 v) : ComplexL2)
  have hsum : F (∑ i : Fin 3, H i i) = ∑ i : Fin 3, F (H i i) := by
    change 𝓕 (complexifyL2LI (∑ i : Fin 3, H i i)) = ∑ i : Fin 3, 𝓕 (complexifyL2LI (H i i))
    rw [map_sum, fourier_sum]
  have hpoint : ∀ᵐ ξ : Space ∂volume,
      (∑ i : Fin 3, ∑ j : Fin 3, ‖F (H i j) ξ‖ ^ 2) =
        ‖F (∑ i : Fin 3, H i i) ξ‖ ^ 2 := by
    filter_upwards [spatialWeakGradient_fourier_ae hu,
      ae_all_iff.mpr (fun i => spatialWeakGradient_fourier_ae (hG i)),
      Lp.coeFn_finsetSum Finset.univ (fun i : Fin 3 => F (H i i))]
      with ξ h₁ h₂ hSumAE
    let a (i : Fin 3) := inner ℝ ξ (coordinateVector i)
    let c : ℂ := 2 * Real.pi * Complex.I
    let z : ComplexVector := (c * c) • F u ξ
    have hm (i j : Fin 3) : F (H i j) ξ = (a i * a j) • z := by
      change (𝓕 (complexifyL2 (H i j)) : ComplexL2) ξ = _
      rw [h₂ i j, h₁ i]
      change (c * (a j : ℂ)) • ((c * (a i : ℂ)) • F u ξ) = (a i * a j) • z
      rw [← IsScalarTower.algebraMap_smul ℂ (a i * a j) z, smul_smul]
      change _ = ((a i * a j : ℝ) : ℂ) • z
      simp only [z, smul_smul, Complex.ofReal_mul]
      congr 1
      ring
    rw [hsum]
    change (∑ i : Fin 3, ∑ j : Fin 3, ‖F (H i j) ξ‖ ^ 2) =
      ‖(∑ i : Fin 3, F (H i i)) ξ‖ ^ 2
    rw [show (∑ i : Fin 3, F (H i i)) ξ = ∑ i : Fin 3, F (H i i) ξ from hSumAE]
    simp_rw [hm, ← pow_two, ← Finset.sum_smul]
    exact hessian_fourier_multiplier_sq_sum a z
  have hint (i j : Fin 3) : Integrable (fun ξ : Space => ‖F (H i j) ξ‖ ^ 2) volume :=
    integrable_fourier_energy (H i j)
  calc
    _ = ∑ i : Fin 3, ∑ j : Fin 3, ∫ ξ : Space, ‖F (H i j) ξ‖ ^ 2 := by
      simp only [F, integral_fourier_energy]
    _ = ∫ ξ : Space, ∑ i : Fin 3, ∑ j : Fin 3, ‖F (H i j) ξ‖ ^ 2 := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun j _ => hint i j)]
    _ = ∫ ξ : Space, ‖F (∑ i : Fin 3, H i i) ξ‖ ^ 2 := integral_congr_ae hpoint
    _ = _ := integral_fourier_energy _

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_laplacian_norm_sq_eq_hessian

namespace Mejor.Fourierman
open MeasureTheory MethbokeAddon.QuasiFeffermanA
open scoped ENNReal BigOperators

/-- For a classical slice with square-integrable derivatives through order two,
the L² Hessian operator norm is controlled by the classical Laplacian. -/
theorem wholeSpaceThree_classical_hessian_L2_le_laplacian
    (v : Space → Space) (hv : ContDiff ℝ 1 v) (hv' : ContDiff ℝ 1 (fderiv ℝ v))
    (hL2 : MemLp v 2 volume)
    (h₁ : ∀ i : Fin 3, MemLp (fun x => fderiv ℝ v x (coordinateVector i)) 2 volume)
    (h₂ : ∀ i j : Fin 3, MemLp (fun x =>
      fderiv ℝ (fderiv ℝ v) x (coordinateVector i) (coordinateVector j)) 2 volume) :
    eLpNorm (fderiv ℝ (fderiv ℝ v)) 2 volume ≤
      eLpNorm (fun x => ∑ i : Fin 3,
        fderiv ℝ (fderiv ℝ v) x (coordinateVector i) (coordinateVector i)) 2 volume := by
  let V (i : Fin 3) (x : Space) := fderiv ℝ v x (coordinateVector i)
  let d (i j : Fin 3) (x : Space) :=
    fderiv ℝ (fderiv ℝ v) x (coordinateVector i) (coordinateVector j)
  have hc (i : Fin 3) : ContDiff ℝ 1 (V i) := hv'.clm_apply contDiff_const
  have hd (i j : Fin 3) (x : Space) : fderiv ℝ (V i) x (coordinateVector j) = d j i x := by
    change fderiv ℝ (fun y => fderiv ℝ v y (coordinateVector i)) x (coordinateVector j) = _
    rw [fderiv_clm_apply (hv'.differentiable one_ne_zero x) (differentiableAt_const (coordinateVector i))]
    simp [d, ContinuousLinearMap.flip_apply]
  have hL2' (i j : Fin 3) :
      MemLp (fun x => fderiv ℝ (V i) x (coordinateVector j)) 2 volume := by
    simpa only [hd] using h₂ j i
  obtain ⟨U, _, hU⟩ := wholeSpaceThree_exists_nativeH1 v hv hL2 h₁
  choose W hW hDW using fun i : Fin 3 =>
    wholeSpaceThree_exists_nativeH1 (V i) (hc i) (h₁ i) (hL2' i)
  let G (i : Fin 3) := physicalH1Gradient i U
  let H (i j : Fin 3) := physicalH1Gradient j (W i)
  have hG (i : Fin 3) : physicalH1Velocity (W i) = G i :=
    Lp.ext ((hW i).symm.trans (hU i))
  have hweak (i : Fin 3) : SpatialWeakGradient (G i) (H i) := by
    rw [← hG]
    exact physicalH1_weakGradient (W i)
  have hAE (i j : Fin 3) : d j i =ᵐ[volume] (H i j : Space → Space) := by
    simpa only [hd] using hDW i j
  have hsAE : (fun x => ∑ i : Fin 3, d i i x) =ᵐ[volume]
      ((∑ i : Fin 3, H i i) : SpatialL2) := by
    filter_upwards [ae_all_iff.mpr (fun i => hAE i i),
      Lp.coeFn_finsetSum Finset.univ (fun i : Fin 3 => H i i)] with x heq hsum
    rw [hsum]
    exact Finset.sum_congr rfl fun i _ => heq i
  have hlp (v₀ : SpatialL2) : eLpNorm v₀ 2 volume ^ 2 = ENNReal.ofReal (‖v₀‖ ^ 2) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top v₀)]
  have hbound := wholeSpaceThree_hessian_L2_sq_le_entries
    (EuclideanSpace.basisFun (Fin 3) ℝ) v hv'
  simp only [EuclideanSpace.basisFun_apply] at hbound
  rw [← ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)]
  simp only [ENNReal.rpow_two]
  rw [eLpNorm_congr_ae hsAE, hlp]
  refine hbound.trans ?_
  rw [Finset.sum_comm]
  change (∑ i : Fin 3, ∑ j : Fin 3, eLpNorm (d j i) 2 volume ^ 2) ≤ _
  simp_rw [eLpNorm_congr_ae (hAE _ _), hlp]
  rw [← Finset.sum_congr rfl (fun i _ =>
    ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg ‖H i j‖))]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg ‖H i j‖)]
  rw [wholeSpaceThree_laplacian_norm_sq_eq_hessian _ _ _ (physicalH1_weakGradient U) hweak]

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_classical_hessian_L2_le_laplacian

namespace Mejor.Fourierman
open MeasureTheory MethbokeAddon.QuasiFeffermanA
open scoped ENNReal NNReal BigOperators

/-- The classical whole-space convection estimate with only the L² first
derivative and Laplacian seminorms on the right. -/
theorem wholeSpaceThree_convection_L1_le_derivative_laplacian :
    ∃ K₁ K₂ : ℝ≥0, ∀ (v : Space → Space), ContDiff ℝ 1 v →
      ContDiff ℝ 1 (fderiv ℝ v) → MemLp v 2 volume →
      (∀ i : Fin 3, MemLp (fun x => fderiv ℝ v x (coordinateVector i)) 2 volume) →
      (∀ i j : Fin 3, MemLp (fun x =>
        fderiv ℝ (fderiv ℝ v) x (coordinateVector i) (coordinateVector j)) 2 volume) →
      let D := fderiv ℝ v
      let lap := fun x => ∑ i : Fin 3, fderiv ℝ D x (coordinateVector i) (coordinateVector i)
      let A := eLpNorm D 2 volume
      let B := eLpNorm lap 2 volume
      eLpNorm (fun x => inner ℝ (D x (v x)) (lap x)) 1 volume ≤
        (A ^ (1 / 2 : ℝ) * ((K₂ : ℝ≥0∞) * B) ^ (1 / 2 : ℝ)) *
          ((K₁ : ℝ≥0∞) * A) * B := by
  obtain ⟨K₁, hK₁⟩ := wholeSpaceThree_L6_of_finite_energy (F := Space)
  obtain ⟨K₂, hK₂⟩ := wholeSpaceThree_derivative_L3
  refine ⟨K₁, K₂, ?_⟩
  intro v hv hD hv₂ h₁ h₂ D lap A B
  obtain ⟨u, _, huD⟩ := wholeSpaceThree_exists_nativeH1 v hv hv₂ h₁
  have henergy := wholeSpaceThree_fderiv_L2_sq_le_enstrophy
    (EuclideanSpace.basisFun (Fin 3) ℝ) v u hv
    (fun j => by simpa only [EuclideanSpace.basisFun_apply, coordinateVector] using huD j)
  have hA : A ≠ ∞ := by
    intro ht
    change eLpNorm (fderiv ℝ v) 2 volume = ∞ at ht
    rw [ht, ENNReal.top_pow (by decide : (2 : ℕ) ≠ 0)] at henergy
    exact ENNReal.ofReal_ne_top (top_unique henergy)
  have hlap : Continuous lap := by
    have hc : Continuous (fderiv ℝ D) := hD.continuous_fderiv (by norm_num)
    exact continuous_finsetSum _ fun i _ =>
      (hc.clm_apply continuous_const).clm_apply continuous_const
  have hH := wholeSpaceThree_classical_hessian_L2_le_laplacian v hv hD hv₂ h₁ h₂
  have hv6 := hK₁ v hv hv₂.eLpNorm_ne_top
  have hD3 := hK₂ v hD hA
  refine (wholeSpaceThree_convection_pairing_L1 v D lap hv.continuous hD.continuous hlap).trans ?_
  apply mul_le_mul_of_nonneg_right _ bot_le
  apply mul_le_mul' _ hv6
  refine hD3.trans ?_
  exact mul_le_mul_of_nonneg_left
    (ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left hH bot_le) (by norm_num)) bot_le

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_convection_L1_le_derivative_laplacian

namespace Mejor.Fourierman
open MeasureTheory MethbokeAddon.QuasiFeffermanA
open scoped ENNReal NNReal BigOperators

/-- The absolute real convection integral is bounded by the cubic powers
of the square roots of the first-derivative and Laplacian L² norms. -/
theorem wholeSpaceThree_convection_integral_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Space → Space), ContDiff ℝ 1 v →
      ContDiff ℝ 1 (fderiv ℝ v) → MemLp v 2 volume →
      (∀ i : Fin 3, MemLp (fun x => fderiv ℝ v x (coordinateVector i)) 2 volume) →
      (∀ i j : Fin 3, MemLp (fun x =>
        fderiv ℝ (fderiv ℝ v) x (coordinateVector i) (coordinateVector j)) 2 volume) →
      let D := fderiv ℝ v
      let lap := fun x => ∑ i : Fin 3, fderiv ℝ D x (coordinateVector i) (coordinateVector i)
      let A := (eLpNorm D 2 volume).toReal
      let B := (eLpNorm lap 2 volume).toReal
      |∫ x, inner ℝ (D x (v x)) (lap x)| ≤ C * (Real.sqrt A) ^ 3 * (Real.sqrt B) ^ 3 := by
  obtain ⟨K₁, K₂, hK⟩ := wholeSpaceThree_convection_L1_le_derivative_laplacian
  refine ⟨(K₁ : ℝ) * Real.sqrt (K₂ : ℝ), by positivity, ?_⟩
  intro v hv hD hv₂ h₁ h₂ D lap A B
  let X := eLpNorm D 2 volume
  let Z := eLpNorm lap 2 volume
  obtain ⟨u, _, huD⟩ := wholeSpaceThree_exists_nativeH1 v hv hv₂ h₁
  have hx := wholeSpaceThree_fderiv_L2_sq_le_enstrophy
    (EuclideanSpace.basisFun (Fin 3) ℝ) v u hv
    (fun j => by simpa only [EuclideanSpace.basisFun_apply, coordinateVector] using huD j)
  have hX : X ≠ ∞ := by
    intro ht
    change eLpNorm (fderiv ℝ v) 2 volume = ∞ at ht
    rw [ht, ENNReal.top_pow (by decide : (2 : ℕ) ≠ 0)] at hx
    exact ENNReal.ofReal_ne_top (top_unique hx)
  have hLap : MemLp lap 2 volume := by
    exact memLp_finsetSum Finset.univ (fun i _ => h₂ i i)
  have hZ : Z ≠ ∞ := hLap.eLpNorm_ne_top
  let g : Space → ℝ := fun x => inner ℝ (D x (v x)) (lap x)
  let R := (X ^ (1 / 2 : ℝ) * ((K₂ : ℝ≥0∞) * Z) ^ (1 / 2 : ℝ)) *
    ((K₁ : ℝ≥0∞) * X) * Z
  have hR : R ≠ ∞ := by
    dsimp [R]
    apply ENNReal.mul_ne_top
    · apply ENNReal.mul_ne_top
      · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hX)
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top ENNReal.coe_ne_top hZ))
      · exact ENNReal.mul_ne_top ENNReal.coe_ne_top hX
    · exact hZ
  have hi : ENNReal.ofReal |∫ x, g x| ≤ eLpNorm g 1 volume := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    simpa only [← ofReal_norm, Real.norm_eq_abs] using
      (enorm_integral_le_lintegral_enorm (μ := volume) g)
  have hreal := ENNReal.toReal_mono hR (hi.trans (hK v hv hD hv₂ h₁ h₂))
  change (ENNReal.ofReal |∫ x, g x|).toReal ≤ R.toReal at hreal
  rw [ENNReal.toReal_ofReal (abs_nonneg _)] at hreal
  refine hreal.trans_eq ?_
  dsimp [R, A, B, X, Z]
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.coe_toReal, ← Real.sqrt_eq_rpow]
  rw [Real.sqrt_mul (show 0 ≤ (K₂ : ℝ) by positivity)]
  let a := (eLpNorm D 2 volume).toReal
  let b := (eLpNorm lap 2 volume).toReal
  have hcub (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x * x = (Real.sqrt x) ^ 3 := by
    calc
      _ = Real.sqrt x * (Real.sqrt x) ^ 2 := by rw [Real.sq_sqrt hx]
      _ = _ := by ring
  calc
    _ = (K₁ : ℝ) * Real.sqrt (K₂ : ℝ) * (Real.sqrt a * a) * (Real.sqrt b * b) := by
      dsimp [a, b]
      ring
    _ = _ := by rw [hcub a ENNReal.toReal_nonneg, hcub b ENNReal.toReal_nonneg]

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_convection_integral_bound

namespace Mejor.Fourierman
open MeasureTheory MethbokeAddon.QuasiFeffermanA
open scoped ENNReal BigOperators

/-- The native enstrophy balance and the physical convection estimate imply
the cubic differential inequality, with a constant uniform over slices. -/
theorem wholeSpaceThree_cubic_of_enstrophy_balance (ν : ℝ) (hν : 0 < ν) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ (v : Space → Space) (u : PhysicalH1) (d : ℝ),
      ContDiff ℝ 1 v → ContDiff ℝ 1 (fderiv ℝ v) →
      v =ᵐ[volume] (physicalH1Velocity u : Space → Space) →
      (∀ i : Fin 3, MemLp (fun x => fderiv ℝ v x (coordinateVector i)) 2 volume) →
      (∀ i j : Fin 3, MemLp (fun x =>
        fderiv ℝ (fderiv ℝ v) x (coordinateVector i) (coordinateVector j)) 2 volume) →
      let D := fderiv ℝ v
      let lap := fun x => ∑ i : Fin 3, fderiv ℝ D x (coordinateVector i) (coordinateVector i)
      let B := (eLpNorm lap 2 volume).toReal
      d + 2 * ν * B ^ 2 = 2 * (∫ x, inner ℝ (D x (v x)) (lap x)) →
      d ≤ k * physicalH1Enstrophy u ^ 3 := by
  obtain ⟨C, hC, hconv⟩ := wholeSpaceThree_convection_integral_bound
  refine ⟨2 * (C ^ 4 / ν ^ 3), by positivity, ?_⟩
  intro v u d hv hD hvu h₁ h₂ D lap B hbal
  have hv₂ : MemLp v 2 volume := (Lp.memLp (physicalH1Velocity u)).ae_eq hvu.symm
  let A := (eLpNorm D 2 volume).toReal
  let Y := physicalH1Enstrophy u
  have hY : 0 ≤ Y := physicalH1Enstrophy_nonneg u
  have hnorm := wholeSpaceThree_fderiv_L2_sq_le_enstrophy
    (EuclideanSpace.basisFun (Fin 3) ℝ) v u hv
    (fun j => by simpa only [EuclideanSpace.basisFun_apply, coordinateVector] using
      wholeSpaceThree_native_gradient_of_classical_velocity v u hv hvu h₁ j)
  have hAY : A ^ 2 ≤ Y := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm
    simpa only [A, D, Y, ENNReal.toReal_pow, ENNReal.toReal_ofReal hY] using h
  have hN := hconv v hv hD hv₂ h₁ h₂
  have hYoung := wholeSpaceThree_cubic_viscous_absorption
    (C := C) (a := Real.sqrt A) (b := Real.sqrt B)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hC hν
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hBpow : Real.sqrt B ^ 4 = B ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hB]
  have hApow : Real.sqrt A ^ 12 = (A ^ 2) ^ 3 := by
    rw [show (12 : ℕ) = 2 * 6 by decide, pow_mul, Real.sq_sqrt hA]
    ring
  rw [hBpow, hApow] at hYoung
  have hbound := hN.trans (hYoung.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sq_nonneg A) hAY 3) (by positivity : 0 ≤ C ^ 4 / ν ^ 3))))
  have hsigned := (le_abs_self (∫ x, inner ℝ (D x (v x)) (lap x))).trans hbound
  linarith

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_cubic_of_enstrophy_balance

namespace Mejor.Fourierman
open MethbokeAddon.QuasiFeffermanA
open scoped BigOperators

/-- Differentiate native enstrophy along a differentiable H¹ trajectory. -/
theorem wholeSpaceThree_enstrophy_hasDerivAt
    (u : ℝ → PhysicalH1) (uₜ : PhysicalH1) (t : ℝ) (hu : HasDerivAt u uₜ t) :
    HasDerivAt (fun s => physicalH1Enstrophy (u s))
      (2 * ∑ j : Fin 3, inner ℝ (physicalH1Gradient j (u t)) (physicalH1Gradient j uₜ)) t := by
  unfold physicalH1Enstrophy
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro j _
  exact ((physicalH1Gradient j).hasFDerivAt.comp_hasDerivAt t hu).norm_sq

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_enstrophy_hasDerivAt

namespace Mejor.Fourierman
open MeasureTheory FourierTransform MethbokeAddon.QuasiFeffermanA
open MethbokeAddon.QuasiFeffermanA.H1Fourier
open QFA.Endpoints.Agmon (ComplexL2)
open QFA.Endpoints.Representation QFA.LC001SpectralReduction
open scoped FourierTransform

/-- Native L² weak derivatives are skew adjoints in each coordinate.
The Fourier multiplier is purely imaginary, so the adjoint moves the
derivative to the other factor with a minus sign. -/
theorem wholeSpaceThree_weakGradient_inner_by_parts
    (u v : SpatialL2) (G H : Fin 3 → SpatialL2)
    (hu : SpatialWeakGradient u G) (hv : SpatialWeakGradient v H) (j : Fin 3) :
    inner ℝ (G j) v = -inner ℝ u (H j) := by
  let F (w : SpatialL2) := (𝓕 (complexifyL2 w) : ComplexL2)
  have hreal (x y : SpatialL2) : (inner ℂ (F x) (F y)).re = inner ℝ x y := by
    change (inner ℂ (𝓕 (complexifyL2 x)) (𝓕 (complexifyL2 y))).re = _
    rw [Lp.inner_fourier_eq]
    let _ : InnerProductSpace ℝ ComplexL2 := InnerProductSpace.rclikeToReal ℂ ComplexL2
    exact complexifyL2LI.inner_map_map x y
  have hc : inner ℂ (F (G j)) (F v) = -inner ℂ (F u) (F (H j)) := by
    rw [L2.inner_def, L2.inner_def, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [spatialWeakGradient_fourier_ae hu, spatialWeakGradient_fourier_ae hv]
      with ξ h₁ h₂
    change inner ℂ ((𝓕 (complexifyL2 (G j)) : ComplexL2) ξ) (F v ξ) =
      -inner ℂ (F u ξ) ((𝓕 (complexifyL2 (H j)) : ComplexL2) ξ)
    rw [h₁ j, h₂ j]
    change inner ℂ (_ • F u ξ) (F v ξ) = -inner ℂ (F u ξ) (_ • F v ξ)
    rw [inner_smul_left, inner_smul_right]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    ring
  have h := congrArg Complex.re hc
  change (inner ℂ (F (G j)) (F v)).re = (-inner ℂ (F u) (F (H j))).re at h
  rwa [Complex.neg_re, hreal, hreal] at h

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_weakGradient_inner_by_parts

namespace Mejor.Fourierman
open MethbokeAddon.QuasiFeffermanA
open scoped BigOperators

/-- Move the spatial derivatives in the native enstrophy derivative to
the Laplacian of the original velocity. -/
theorem wholeSpaceThree_enstrophy_hasDerivAt_laplacian
    (u : ℝ → PhysicalH1) (uₜ : PhysicalH1) (t : ℝ) (hu : HasDerivAt u uₜ t)
    (H : Fin 3 → Fin 3 → SpatialL2)
    (hH : ∀ i, SpatialWeakGradient (physicalH1Gradient i (u t)) (H i)) :
    HasDerivAt (fun s => physicalH1Enstrophy (u s))
      (-2 * inner ℝ (∑ i : Fin 3, H i i) (physicalH1Velocity uₜ)) t := by
  have h := wholeSpaceThree_enstrophy_hasDerivAt u uₜ t hu
  have hpair (i : Fin 3) :
      inner ℝ (physicalH1Gradient i (u t)) (physicalH1Gradient i uₜ) =
        -inner ℝ (H i i) (physicalH1Velocity uₜ) := by
    have hparts := wholeSpaceThree_weakGradient_inner_by_parts
      (physicalH1Gradient i (u t)) (physicalH1Velocity uₜ) (H i)
      (fun j => physicalH1Gradient j uₜ) (hH i) (physicalH1_weakGradient uₜ) i
    linarith
  simp_rw [hpair] at h
  rw [Finset.sum_neg_distrib, ← sum_inner, mul_neg, ← neg_mul] at h
  exact h

/-- Test the native L² momentum equation against the Laplacian. Pressure
orthogonality is the spatial input to this identity. -/
theorem wholeSpaceThree_enstrophy_balance_of_momentum
    (u : ℝ → PhysicalH1) (uₜ : PhysicalH1) (t ν : ℝ) (hu : HasDerivAt u uₜ t)
    (H : Fin 3 → Fin 3 → SpatialL2)
    (hH : ∀ i, SpatialWeakGradient (physicalH1Gradient i (u t)) (H i))
    (conv pressure : SpatialL2)
    (hMomentum : physicalH1Velocity uₜ + conv + pressure = ν • (∑ i : Fin 3, H i i))
    (hPressure : inner ℝ (∑ i : Fin 3, H i i) pressure = 0) :
    HasDerivAt (fun s => physicalH1Enstrophy (u s))
      (2 * inner ℝ (∑ i : Fin 3, H i i) conv - 2 * ν * ‖∑ i : Fin 3, H i i‖ ^ 2) t := by
  have h := wholeSpaceThree_enstrophy_hasDerivAt_laplacian u uₜ t hu H hH
  let L : SpatialL2 := ∑ i : Fin 3, H i i
  have htest := congrArg (inner ℝ L) hMomentum
  change inner ℝ L (physicalH1Velocity uₜ + conv + pressure) = inner ℝ L (ν • L) at htest
  change inner ℝ L pressure = 0 at hPressure
  rw [inner_add_right, inner_add_right, hPressure, add_zero, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at htest
  have heq : -2 * inner ℝ L (physicalH1Velocity uₜ) =
      2 * inner ℝ L conv - 2 * ν * ‖L‖ ^ 2 := by linarith
  exact heq ▸ h

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_enstrophy_hasDerivAt_laplacian
#print axioms Mejor.Fourierman.wholeSpaceThree_enstrophy_balance_of_momentum

namespace Mejor.Fourierman
open MeasureTheory FourierTransform MethbokeAddon.QuasiFeffermanA
open MethbokeAddon.QuasiFeffermanA.H1Fourier
open QFA.Endpoints.Agmon (ComplexL2)
open QFA.Endpoints.Representation QFA.LC001SpectralReduction
open scoped FourierTransform BigOperators

/-- Transversality in Fourier space survives each native weak derivative. -/
theorem wholeSpaceThree_weakGradient_preserves_fourier_transverse
    (u : SpatialL2) (G : Fin 3 → SpatialL2) (hu : SpatialWeakGradient u G)
    (ht : ∀ᵐ ξ : Space ∂volume,
      inner ℂ (complexifyVectorLI ξ) ((𝓕 (complexifyL2 u) : ComplexL2) ξ) = 0)
    (i : Fin 3) :
    ∀ᵐ ξ : Space ∂volume,
      inner ℂ (complexifyVectorLI ξ) ((𝓕 (complexifyL2 (G i)) : ComplexL2) ξ) = 0 := by
  filter_upwards [ht, spatialWeakGradient_fourier_ae hu] with ξ hz h
  rw [h i, inner_smul_right, hz, mul_zero]

/-- A transverse native Laplacian pairs to zero with any longitudinal
pressure field in L², as transferred through Plancherel. -/
theorem wholeSpaceThree_pressure_orthogonal_to_laplacian
    (u pressure : SpatialL2) (G : Fin 3 → SpatialL2) (H : Fin 3 → Fin 3 → SpatialL2)
    (hu : SpatialWeakGradient u G) (hG : ∀ i, SpatialWeakGradient (G i) (H i))
    (ht : ∀ᵐ ξ : Space ∂volume,
      inner ℂ (complexifyVectorLI ξ) ((𝓕 (complexifyL2 u) : ComplexL2) ξ) = 0)
    (hp : ∀ᵐ ξ : Space ∂volume, ∃ c : ℂ,
      (𝓕 (complexifyL2 pressure) : ComplexL2) ξ = c • complexifyVectorLI ξ) :
    inner ℝ (∑ i : Fin 3, H i i) pressure = 0 := by
  let L : SpatialL2 := ∑ i : Fin 3, H i i
  let F (w : SpatialL2) := (𝓕 (complexifyL2 w) : ComplexL2)
  have hsum : F L = ∑ i : Fin 3, F (H i i) := by
    change 𝓕 (complexifyL2LI (∑ i : Fin 3, H i i)) = ∑ i : Fin 3, 𝓕 (complexifyL2LI (H i i))
    rw [map_sum, fourier_sum]
  have hH (i : Fin 3) := wholeSpaceThree_weakGradient_preserves_fourier_transverse
    (G i) (H i) (hG i) (wholeSpaceThree_weakGradient_preserves_fourier_transverse u G hu ht i) i
  have hc : inner ℂ (F L) (F pressure) = 0 := by
    rw [L2.inner_def, ← integral_zero Space ℂ (μ := volume)]
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr hH, hp,
      Lp.coeFn_finsetSum Finset.univ (fun i : Fin 3 => F (H i i))]
      with ξ hzero hlong hsumAE
    obtain ⟨c, hc⟩ := hlong
    change inner ℂ (F L ξ) (F pressure ξ) = 0
    rw [hsum]
    rw [show (∑ i : Fin 3, F (H i i)) ξ = ∑ i : Fin 3, F (H i i) ξ from hsumAE]
    change F pressure ξ = c • complexifyVectorLI ξ at hc
    rw [hc, inner_smul_right, sum_inner]
    have h (i : Fin 3) : inner ℂ (F (H i i) ξ) (complexifyVectorLI ξ) = 0 := by
      rw [← inner_conj_symm, hzero i, map_zero]
    simp only [h, Finset.sum_const_zero, mul_zero]
  have h := congrArg Complex.re hc
  change (inner ℂ (𝓕 (complexifyL2 L)) (𝓕 (complexifyL2 pressure))).re = 0 at h
  rw [Lp.inner_fourier_eq] at h
  let _ : InnerProductSpace ℝ ComplexL2 := InnerProductSpace.rclikeToReal ℂ ComplexL2
  exact (complexifyL2LI.inner_map_map L pressure).symm.trans h

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_pressure_orthogonal_to_laplacian

namespace Mejor.Fourierman
open MeasureTheory FourierTransform MethbokeAddon.QuasiFeffermanA
open MethbokeAddon.QuasiFeffermanA.LeraySolenoidal MethbokeAddon.QuasiFeffermanA.LerayMultiplier
open QFA.Endpoints.Agmon (ComplexL2)
open QFA.Endpoints.Representation QFA.LC001SpectralReduction
open scoped FourierTransform BigOperators

/-- Weak spatial differentiation preserves the native solenoidal condition. -/
theorem wholeSpaceThree_weakGradient_preserves_solenoidal
    (v : SpatialL2) (G : Fin 3 → SpatialL2)
    (hv : Solenoidal v) (hG : SpatialWeakGradient v G) (i : Fin 3) :
    Solenoidal (G i) := by
  apply (solenoidal_iff_fourier_transverse (G i)).mpr
  exact wholeSpaceThree_weakGradient_preserves_fourier_transverse v G hG
    ((solenoidal_iff_fourier_transverse v).mp hv) i

/-- The native Laplacian of a solenoidal slice is fixed by Leray projection. -/
theorem wholeSpaceThree_laplacian_leray_fixed
    (v : SpatialL2) (G : Fin 3 → SpatialL2) (H : Fin 3 → Fin 3 → SpatialL2)
    (hv : Solenoidal v) (hG : SpatialWeakGradient v G)
    (hH : ∀ i, SpatialWeakGradient (G i) (H i)) :
    realLeray (∑ i : Fin 3, H i i) = ∑ i : Fin 3, H i i := by
  change realLerayCLM (∑ i : Fin 3, H i i) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (realLeray_eq_self_iff_solenoidal (H i i)).mpr
    (wholeSpaceThree_weakGradient_preserves_solenoidal (G i) (H i)
      (wholeSpaceThree_weakGradient_preserves_solenoidal v G hv hG i) (hH i) i)

/-- Projected momentum gives the enstrophy balance for a solenoidal H¹
trajectory, with the original convection pairing restored by orthogonality. -/
theorem wholeSpaceThree_enstrophy_balance_of_projected_momentum
    (u : ℝ → PhysicalH1) (uₜ : PhysicalH1) (t ν : ℝ) (hu : HasDerivAt u uₜ t)
    (hsol : Solenoidal (physicalH1Velocity (u t)))
    (H : Fin 3 → Fin 3 → SpatialL2)
    (hH : ∀ i, SpatialWeakGradient (physicalH1Gradient i (u t)) (H i))
    (conv : SpatialL2)
    (hm : physicalH1Velocity uₜ + realLeray conv = ν • (∑ i : Fin 3, H i i)) :
    HasDerivAt (fun s => physicalH1Enstrophy (u s))
      (2 * inner ℝ (∑ i : Fin 3, H i i) conv - 2 * ν * ‖∑ i : Fin 3, H i i‖ ^ 2) t := by
  let L : SpatialL2 := ∑ i : Fin 3, H i i
  have hL : realLeray L = L := wholeSpaceThree_laplacian_leray_fixed _
    (fun i => physicalH1Gradient i (u t)) H hsol (physicalH1_weakGradient (u t)) hH
  apply wholeSpaceThree_enstrophy_balance_of_momentum u uₜ t ν hu H hH conv
    (realLeray conv - conv)
  · calc
      _ = physicalH1Velocity uₜ + realLeray conv := by abel
      _ = _ := hm
  · change inner ℝ L (realLeray conv - conv) = 0
    rw [inner_sub_right, ← inner_realLeray_left, hL, sub_self]

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_enstrophy_balance_of_projected_momentum

namespace Mejor.Fourierman
open MethbokeAddon.QuasiFeffermanA
open MethbokeAddon.QuasiFeffermanA.LeraySolenoidal MethbokeAddon.QuasiFeffermanA.LerayMultiplier
open scoped Topology BigOperators

/-- A differentiable L² trajectory that is locally solenoidal has a
solenoidal time derivative. -/
theorem wholeSpaceThree_timeDerivative_solenoidal
    {v : ℝ → SpatialL2} {vₜ : SpatialL2} {t : ℝ}
    (hd : HasDerivAt v vₜ t) (hsol : ∀ᶠ s in 𝓝 t, Solenoidal (v s)) :
    Solenoidal vₜ := by
  apply (realLeray_eq_self_iff_solenoidal vₜ).mp
  have hp := realLerayCLM.hasFDerivAt.comp_hasDerivAt t hd
  have heq : v =ᶠ[𝓝 t] realLerayCLM ∘ v := hsol.mono fun s hs =>
    ((realLeray_eq_self_iff_solenoidal (v s)).mpr hs).symm
  exact (hp.congr_of_eventuallyEq heq).unique hd

/-- Project native L² momentum when the pressure belongs to the kernel
of Leray. The time derivative and the Laplacian stay fixed. -/
theorem wholeSpaceThree_project_momentum
    (v : ℝ → SpatialL2) (vₜ : SpatialL2) (t ν : ℝ)
    (hd : HasDerivAt v vₜ t) (hsol : ∀ᶠ s in 𝓝 t, Solenoidal (v s))
    (hsolAt : Solenoidal (v t))
    (G : Fin 3 → SpatialL2) (H : Fin 3 → Fin 3 → SpatialL2)
    (hG : SpatialWeakGradient (v t) G)
    (hH : ∀ i, SpatialWeakGradient (G i) (H i))
    (conv pressure : SpatialL2) (hp : realLeray pressure = 0)
    (hm : vₜ + conv + pressure = ν • (∑ i : Fin 3, H i i)) :
    vₜ + realLeray conv = ν • (∑ i : Fin 3, H i i) := by
  have hdt := (realLeray_eq_self_iff_solenoidal vₜ).mpr
    (wholeSpaceThree_timeDerivative_solenoidal hd hsol)
  have hlap := wholeSpaceThree_laplacian_leray_fixed (v t) G H hsolAt hG hH
  have h := congrArg realLerayCLM hm
  simp only [map_add, map_smul] at h
  change realLeray vₜ + realLeray conv + realLeray pressure =
    ν • realLeray (∑ i : Fin 3, H i i) at h
  simpa only [hdt, hp, add_zero, hlap] using h

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_project_momentum

namespace Mejor.Fourierman
open MeasureTheory FourierTransform MethbokeAddon.QuasiFeffermanA
open MethbokeAddon.QuasiFeffermanA.LerayMultiplier
open QFA.Endpoints.Agmon (ComplexL2 ComplexVector)
open QFA.Endpoints.Representation QFA.LC001SpectralReduction
open scoped FourierTransform

/-- A longitudinal L² field belongs to the kernel of the native Leray
projection, including at the zero frequency. -/
theorem wholeSpaceThree_realLeray_eq_zero_of_longitudinal
    (pressure : SpatialL2)
    (hp : ∀ᵐ ξ : Space ∂volume, ∃ c : ℂ,
      (𝓕 (complexifyL2 pressure) : ComplexL2) ξ = c • complexifyVectorLI ξ) :
    realLeray pressure = 0 := by
  apply complexifyL2LI.injective
  apply (Lp.fourierTransformₗᵢ Space ComplexVector).injective
  change (𝓕 (complexifyL2 (realLeray pressure)) : ComplexL2) = 𝓕 (complexifyL2 0)
  rw [show complexifyL2 0 = 0 from complexifyL2LI.map_zero, FourierTransform.fourier_zero]
  apply Lp.ext
  filter_upwards [realLeray_fourier_ae pressure, hp,
    (Lp.coeFn_zero (E := ComplexVector) (p := 2) (μ := (volume : Measure Space)))]
    with ξ hL hpξ hzero
  obtain ⟨c, hc⟩ := hpξ
  rw [hL, hc, hzero]
  change leraySymbol ξ (c • complexifyVectorLI ξ) = 0
  rw [map_smul]
  have h := Submodule.starProjection_orthogonalComplement_singleton_eq_zero
    (𝕜 := ℂ) (complexifyVectorLI ξ)
  change leraySymbol ξ (complexifyVectorLI ξ) = 0 at h
  rw [h, smul_zero]

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_realLeray_eq_zero_of_longitudinal

namespace Mejor.Fourierman
open MeasureTheory FourierTransform MethbokeAddon.QuasiFeffermanA
open MethbokeAddon.QuasiFeffermanA.LerayMultiplier
open QFA.Endpoints.Agmon (ComplexL2 ComplexVector)
open QFA.Endpoints.Representation QFA.LC001SpectralReduction
open scoped FourierTransform

/-- The pressure term recovered from projected momentum is longitudinal.
The sign here is for momentum written as time derivative plus convection
plus pressure gradient equals viscosity times Laplacian. -/
theorem wholeSpaceThree_recovered_pressure_longitudinal (conv : SpatialL2) :
    ∀ᵐ ξ : Space ∂volume, ∃ c : ℂ,
      (𝓕 (complexifyL2 (realLeray conv - conv)) : ComplexL2) ξ =
        c • complexifyVectorLI ξ := by
  let F (v : SpatialL2) := (𝓕 (complexifyL2 v) : ComplexL2)
  have heq : F (realLeray conv - conv) = F (realLeray conv) - F conv := by
    change 𝓕 (complexifyL2LI (realLeray conv - conv)) =
      𝓕 (complexifyL2LI (realLeray conv)) - 𝓕 (complexifyL2LI conv)
    rw [map_sub]
    exact map_sub (Lp.fourierTransformₗᵢ Space ComplexVector) _ _
  filter_upwards [realLeray_fourier_ae conv, Lp.coeFn_sub (F (realLeray conv)) (F conv)]
    with ξ hL hsub
  change ∃ c : ℂ, F (realLeray conv - conv) ξ = c • complexifyVectorLI ξ
  rw [heq, hsub]
  change F (realLeray conv) ξ = leraySymbol ξ (F conv ξ) at hL
  change ∃ c : ℂ, F (realLeray conv) ξ - F conv ξ = c • complexifyVectorLI ξ
  rw [hL, leraySymbol_formula]
  let c := inner ℂ (complexifyVectorLI ξ) (F conv ξ) / ((‖ξ‖ ^ 2 : ℝ) : ℂ)
  refine ⟨-c, ?_⟩
  change F conv ξ - c • complexifyVectorLI ξ - F conv ξ = _
  rw [neg_smul]
  abel

theorem wholeSpaceThree_recovered_pressure_leray_zero (conv : SpatialL2) :
    realLeray (realLeray conv - conv) = 0 :=
  wholeSpaceThree_realLeray_eq_zero_of_longitudinal _
    (wholeSpaceThree_recovered_pressure_longitudinal conv)

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_recovered_pressure_longitudinal
#print axioms Mejor.Fourierman.wholeSpaceThree_recovered_pressure_leray_zero

namespace Mejor.Fourierman
open MeasureTheory FourierTransform MethbokeAddon.QuasiFeffermanA
open QFA.Endpoints.Agmon (ComplexL2 ComplexVector)
open QFA.Endpoints.Representation QFA.LC001SpectralReduction
open scoped FourierTransform

/-- At every nonzero frequency, the coordinate curl equations imply that
a complex field is a scalar multiple of the real frequency vector. -/
theorem wholeSpaceThree_longitudinal_of_frequency_curl_zero
    (ξ : Space) (z : ComplexVector) (hξ : ξ ≠ 0)
    (hcurl : ∀ i j : Fin 3, (ξ i : ℂ) * z j = (ξ j : ℂ) * z i) :
    ∃ c : ℂ, z = c • complexifyVectorLI ξ := by
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, ξ j ≠ 0 := by
    by_contra h
    apply hξ
    ext i
    exact (not_ne_iff.mp fun hi => h ⟨i, hi⟩)
  have hj' : (ξ j : ℂ) ≠ 0 := by exact_mod_cast hj
  refine ⟨z j / (ξ j : ℂ), ?_⟩
  ext i
  simp only [PiLp.smul_apply, complexifyVectorLI_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div]
  exact ((eq_div_iff hj').mpr (by simpa only [mul_comm] using (hcurl i j).symm))

/-- The nonzero-frequency curl equations imply that a native L² pressure
field lies in the Leray kernel. The zero frequency has zero volume. -/
theorem wholeSpaceThree_pressure_leray_zero_of_frequency_curl_zero
    (p : SpatialL2)
    (hcurl : ∀ᵐ ξ : Space ∂volume, ∀ i j : Fin 3,
      (ξ i : ℂ) * (𝓕 (complexifyL2 p) : ComplexL2) ξ j =
        (ξ j : ℂ) * (𝓕 (complexifyL2 p) : ComplexL2) ξ i) :
    MethbokeAddon.QuasiFeffermanA.LerayMultiplier.realLeray p = 0 := by
  apply wholeSpaceThree_realLeray_eq_zero_of_longitudinal
  have hn : ∀ᵐ ξ : Space ∂volume, ξ ≠ 0 := by
    simp [ae_iff]
  filter_upwards [hcurl, hn] with ξ hξ hx
  exact wholeSpaceThree_longitudinal_of_frequency_curl_zero ξ _ hx hξ

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_pressure_leray_zero_of_frequency_curl_zero

namespace Mejor.Fourierman
open MethbokeAddon.QuasiFeffermanA
open MethbokeAddon.QuasiFeffermanA.LeraySolenoidal MethbokeAddon.QuasiFeffermanA.LerayMultiplier
open scoped InnerProductSpace

/-- The Leray kernel is precisely the L²-closed span of compact smooth
pressure gradients, independently of any scalar pressure normalization. -/
theorem wholeSpaceThree_leray_kernel_eq_gradient_closure (p : SpatialL2) :
    realLeray p = 0 ↔
      p ∈ (Submodule.span ℝ (Set.range scalarTestGradientL2)).topologicalClosure := by
  let G := Submodule.span ℝ (Set.range scalarTestGradientL2)
  have hsol (v : SpatialL2) : Solenoidal v ↔ v ∈ Gᗮ := by
    rw [solenoidal_iff_testCLM, Submodule.mem_orthogonal]
    constructor
    · intro hv g hg
      have hker : G ≤ (innerSL ℝ v).ker := Submodule.span_le.mpr (by
        rintro _ ⟨φ, rfl⟩
        change inner ℝ v (scalarTestGradientL2 φ) = 0
        rw [real_inner_comm]
        exact hv φ)
      have h := hker hg
      change inner ℝ v g = 0 at h
      rwa [real_inner_comm] at h
    · intro hv φ
      exact hv _ (Submodule.subset_span (Set.mem_range_self φ))
  change realLeray p = 0 ↔ p ∈ G.topologicalClosure
  rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
  constructor
  · intro hp v hv
    have hfixed := (realLeray_eq_self_iff_solenoidal v).mpr ((hsol v).mpr hv)
    rw [← hfixed, inner_realLeray_left, hp, inner_zero_right]
  · intro hp
    have hsolP : Solenoidal (realLeray p) :=
      (realLeray_eq_self_iff_solenoidal _).mp (realLeray_idempotent p)
    have h := hp (realLeray p) ((hsol _).mp hsolP)
    have hself := inner_realLeray_left (realLeray p) p
    rw [realLeray_idempotent] at hself
    exact inner_self_eq_zero.mp (hself.symm.trans h)

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_leray_kernel_eq_gradient_closure

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA

theorem wholeSpaceThree_scalarGradient_mul
    (χ ψ : Space → ℝ) (x : Space)
    (hχ : DifferentiableAt ℝ χ x) (hψ : DifferentiableAt ℝ ψ x) :
    scalarGradient (fun y => χ y * ψ y) x =
      χ x • scalarGradient ψ x + ψ x • scalarGradient χ x := by
  ext j
  change fderiv ℝ (fun y => χ y * ψ y) x (coordinateVector j) =
    χ x * fderiv ℝ ψ x (coordinateVector j) +
      ψ x * fderiv ℝ χ x (coordinateVector j)
  rw [show (fun y => χ y * ψ y) = χ * ψ from rfl, fderiv_mul hχ hψ]
  simp

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_scalarGradient_mul

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA

theorem wholeSpaceThree_cutoff_scalarGradient_eventually_eq
    (ψ : Space → ℝ) (x : Space) :
    (fun n => scalarGradient (fun y => wholeSpaceThreeCutoff n y * ψ y) x)
      =ᶠ[Filter.atTop] fun _ => scalarGradient ψ x := by
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hxn : ‖x‖ < (n : ℝ) + 1 := by linarith
  have heq : (fun y => wholeSpaceThreeCutoff n y * ψ y) =ᶠ[𝓝 x] ψ := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hxn] with y hy
    let b : ContDiffBump (0 : Space) := ⟨1, 2, by norm_num, by norm_num⟩
    have hr : 0 < (n : ℝ) + 1 := by positivity
    have hball : ((n : ℝ) + 1)⁻¹ • y ∈ Metric.closedBall (0 : Space) b.rIn := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr)]
      change ((n : ℝ) + 1)⁻¹ * ‖y‖ ≤ 1
      rw [← div_eq_inv_mul]
      exact (div_le_iff₀ hr).mpr (by simpa using hy.le)
    change b (((n : ℝ) + 1)⁻¹ • y) * ψ y = ψ y
    rw [b.one_of_mem_closedBall hball, one_mul]
  simp only [scalarGradient, heq.fderiv_eq]

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_cutoff_scalarGradient_eventually_eq

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA

theorem wholeSpaceThree_scalarGradient_eq_gradient (ψ : Space → ℝ) (x : Space) :
    scalarGradient ψ x = gradient ψ x := by
  ext j
  change fderiv ℝ ψ x (coordinateVector j) = gradient ψ x j
  rw [← inner_gradient_left, ← EuclideanSpace.inner_basisFun_real]
  congr 1
  simp [coordinateVector, EuclideanSpace.basisFun_apply]

theorem wholeSpaceThree_norm_scalarGradient (ψ : Space → ℝ) (x : Space) :
    ‖scalarGradient ψ x‖ = ‖fderiv ℝ ψ x‖ := by
  rw [wholeSpaceThree_scalarGradient_eq_gradient, ← toDual_gradient]
  exact ((InnerProductSpace.toDual ℝ Space).norm_map _).symm

theorem wholeSpaceThree_cutoff_scalarGradient_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ψ : Space → ℝ), ContDiff ℝ 1 ψ →
      ∀ (n : ℕ) (x : Space),
      ‖scalarGradient (fun y => wholeSpaceThreeCutoff n y * ψ y) x‖ ≤
        ‖scalarGradient ψ x‖ + C * ‖ψ x‖ := by
  obtain ⟨C, hC, hbound⟩ := wholeSpaceThree_cutoff_velocity_fderiv_bound (F := ℝ)
  refine ⟨C, hC, fun ψ hψ n x => ?_⟩
  simp only [wholeSpaceThree_norm_scalarGradient]
  refine (hbound ψ hψ n x).trans (add_le_add_right ?_ _)
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have hnonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  exact mul_le_mul_of_nonneg_right
    ((div_le_iff₀ (by positivity)).mpr (by simpa using mul_le_mul_of_nonneg_left hn hC))
    (norm_nonneg _)

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_cutoff_scalarGradient_bound

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA

set_option maxHeartbeats 900000 in
theorem wholeSpaceThree_cutoff_scalarGradient_eLpNorm_tendsto
    (ψ : Space → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (hp : MemLp ψ 2 volume) (hg : MemLp (scalarGradient ψ) 2 volume) :
    Filter.Tendsto
      (fun n => eLpNorm (fun x =>
        scalarGradient (fun y => wholeSpaceThreeCutoff n y * ψ y) x -
          scalarGradient ψ x) 2 volume) Filter.atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := wholeSpaceThree_cutoff_scalarGradient_bound
  let D : ℕ → Space → Space := fun n x =>
    scalarGradient (fun y => wholeSpaceThreeCutoff n y * ψ y) x - scalarGradient ψ x
  let B : Space → ℝ := fun x => (‖scalarGradient ψ x‖ + C * ‖ψ x‖) + ‖scalarGradient ψ x‖
  have hB : MemLp B 2 volume := (hg.norm.add (hp.norm.const_smul C)).add hg.norm
  have hBn (x) : 0 ≤ B x := by dsimp [B]; positivity
  have hD (n) : Continuous (D n) := by
    have hc : ContDiff ℝ 1 (fun y => wholeSpaceThreeCutoff n y * ψ y) :=
      (wholeSpaceThree_cutoff_approximation ψ hψ).1 n
    have cg (v : Space → ℝ) (hv : ContDiff ℝ 1 v) : Continuous (scalarGradient v) := by
      change Continuous (fun x => scalarGradient v x)
      simp only [wholeSpaceThree_scalarGradient_eq_gradient]
      exact (InnerProductSpace.toDual ℝ Space).symm.continuous.comp
        (hv.continuous_fderiv (by norm_num))
    exact (cg _ hc).sub (cg _ hψ)
  have he (n) (x) : ‖D n x‖ₑ ≤ ‖B x‖ₑ := by
    have hh : ‖D n x‖ ≤ ‖B x‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (hBn x)]
      exact (norm_sub_le _ _).trans (add_le_add_left (hbound ψ hψ n x) _)
    exact ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp hh)
  have hlim : Filter.Tendsto (fun n => ∫⁻ x, ‖D n x‖ₑ ^ ((2 : ℝ≥0∞).toReal))
      Filter.atTop (𝓝 0) := by
    rw [← lintegral_zero (μ := (volume : Measure Space))]
    refine tendsto_lintegral_of_dominated_convergence' (f := fun _ => 0)
      (fun x => ‖B x‖ₑ ^ ((2 : ℝ≥0∞).toReal))
      (fun n => (ENNReal.continuous_rpow_const.comp (hD n).enorm).aemeasurable)
      (fun n => Filter.Eventually.of_forall fun x => ENNReal.rpow_le_rpow (he n x) (by positivity))
      ((lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by norm_num)
        hB.eLpNorm_lt_top).ne) ?_
    exact Filter.Eventually.of_forall fun x =>
      tendsto_const_nhds.congr' ((wholeSpaceThree_cutoff_scalarGradient_eventually_eq ψ x).mono
        fun n hn => by simp [D, hn])
  change Filter.Tendsto (fun n => eLpNorm (D n) 2 volume) Filter.atTop (𝓝 0)
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
  have hc : Continuous (fun z : ℝ≥0∞ => z ^ (((2 : ℝ≥0∞).toReal)⁻¹)) :=
    ENNReal.continuous_rpow_const
  simpa [Function.comp_def] using hc.continuousAt.tendsto.comp hlim

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_cutoff_scalarGradient_eLpNorm_tendsto

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA
open MethbokeAddon.QuasiFeffermanA.LerayMultiplier
open scoped ContDiff

theorem wholeSpaceThree_leray_scalarGradient_eq_zero
    (ψ : Space → ℝ) (hψ : ContDiff ℝ (∞ : WithTop ℕ∞) ψ)
    (hp : MemLp ψ 2 volume) (hg : MemLp (scalarGradient ψ) 2 volume) :
    realLeray (hg.toLp (scalarGradient ψ)) = 0 := by
  have hψ₁ : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  let φ (n : ℕ) : CompactSmoothScalarTest := {
    value := fun x => wholeSpaceThreeCutoff n x * ψ x
    smooth := by
      let b : ContDiffBump (0 : Space) := ⟨1, 2, by norm_num, by norm_num⟩
      change ContDiff ℝ _ (fun x => b (((n : ℝ) + 1)⁻¹ • x) * ψ x)
      exact (b.contDiff.comp (by fun_prop)).mul hψ
    compact_support := (wholeSpaceThree_cutoff_approximation ψ hψ₁).2.1 n }
  have hm (n : ℕ) : MemLp (scalarGradient (φ n).value) 2 volume :=
    (scalarGradient_continuous (φ n).smooth).memLp_of_hasCompactSupport
      (scalarGradient_hasCompactSupport (φ n).compact_support)
  have ht : Filter.Tendsto (fun n => scalarTestGradientL2 (φ n)) Filter.atTop
      (𝓝 (hg.toLp (scalarGradient ψ))) := by
    change Filter.Tendsto (fun n => (hm n).toLp (scalarGradient (φ n).value))
      Filter.atTop (𝓝 (hg.toLp (scalarGradient ψ)))
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hm _ hg).mpr
    exact wholeSpaceThree_cutoff_scalarGradient_eLpNorm_tendsto ψ hψ₁ hp hg
  apply (wholeSpaceThree_leray_kernel_eq_gradient_closure _).mpr
  exact isClosed_closure.mem_of_tendsto ht (Filter.Eventually.of_forall fun n =>
    subset_closure (Submodule.subset_span (Set.mem_range_self (φ n))))

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_leray_scalarGradient_eq_zero

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA
open MethbokeAddon.QuasiFeffermanA.LerayMultiplier
open scoped ContDiff InnerProductSpace

/-- The classical pressure gradient drops out of the enstrophy balance
when the pressure and its gradient are square-integrable. -/
theorem wholeSpaceThree_enstrophy_balance_of_scalar_pressure
    (u : ℝ → PhysicalH1) (uₜ : PhysicalH1) (t ν : ℝ) (hu : HasDerivAt u uₜ t)
    (hsol : Solenoidal (physicalH1Velocity (u t)))
    (H : Fin 3 → Fin 3 → SpatialL2)
    (hH : ∀ i, SpatialWeakGradient (physicalH1Gradient i (u t)) (H i))
    (conv : SpatialL2) (ψ : Space → ℝ) (hψ : ContDiff ℝ (∞ : WithTop ℕ∞) ψ)
    (hp : MemLp ψ 2 volume) (hg : MemLp (scalarGradient ψ) 2 volume)
    (hm : physicalH1Velocity uₜ + conv + hg.toLp (scalarGradient ψ) =
      ν • (∑ i : Fin 3, H i i)) :
    HasDerivAt (fun s => physicalH1Enstrophy (u s))
      (2 * inner ℝ (∑ i : Fin 3, H i i) conv - 2 * ν * ‖∑ i : Fin 3, H i i‖ ^ 2) t := by
  refine wholeSpaceThree_enstrophy_balance_of_momentum u uₜ t ν hu H hH conv
    (hg.toLp (scalarGradient ψ)) hm ?_
  have hL := wholeSpaceThree_laplacian_leray_fixed _ _ H hsol
    (physicalH1_weakGradient (u t)) hH
  rw [← hL, inner_realLeray_left, wholeSpaceThree_leray_scalarGradient_eq_zero ψ hψ hp hg,
    inner_zero_right]

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_enstrophy_balance_of_scalar_pressure

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA
open scoped ContDiff InnerProductSpace

/-- An almost-everywhere momentum identity determines an L² pressure
gradient from the other L² terms. -/
theorem wholeSpaceThree_pressure_gradient_toLp_of_momentum
    (vₜ conv diffusion : SpatialL2) (ψ : Space → ℝ)
    (hm : ∀ᵐ x ∂volume, vₜ x + conv x + scalarGradient ψ x = diffusion x) :
    ∃ hg : MemLp (scalarGradient ψ) 2 volume,
      vₜ + conv + hg.toLp (scalarGradient ψ) = diffusion := by
  let g : SpatialL2 := diffusion - (vₜ + conv)
  have heq : g =ᵐ[volume] scalarGradient ψ := by
    filter_upwards [Lp.coeFn_sub diffusion (vₜ + conv), Lp.coeFn_add vₜ conv, hm]
      with x hsub hadd hx
    change g x = diffusion x - (vₜ + conv) x at hsub
    change (vₜ + conv) x = vₜ x + conv x at hadd
    rw [hsub, hadd, ← hx, add_sub_cancel_left]
  have hg : MemLp (scalarGradient ψ) 2 volume := (memLp_congr_ae heq).mp (Lp.memLp g)
  refine ⟨hg, ?_⟩
  have hrep : hg.toLp (scalarGradient ψ) = g := Lp.ext (hg.coeFn_toLp.trans heq.symm)
  rw [hrep]
  dsimp [g]
  abel

theorem wholeSpaceThree_enstrophy_balance_of_ae_momentum
    (u : ℝ → PhysicalH1) (uₜ : PhysicalH1) (t ν : ℝ) (hu : HasDerivAt u uₜ t)
    (hsol : Solenoidal (physicalH1Velocity (u t)))
    (H : Fin 3 → Fin 3 → SpatialL2)
    (hH : ∀ i, SpatialWeakGradient (physicalH1Gradient i (u t)) (H i))
    (conv : SpatialL2) (ψ : Space → ℝ) (hψ : ContDiff ℝ (∞ : WithTop ℕ∞) ψ)
    (hp : MemLp ψ 2 volume)
    (hm : ∀ᵐ x ∂volume, physicalH1Velocity uₜ x + conv x + scalarGradient ψ x =
      (ν • (∑ i : Fin 3, H i i) : SpatialL2) x) :
    HasDerivAt (fun s => physicalH1Enstrophy (u s))
      (2 * inner ℝ (∑ i : Fin 3, H i i) conv - 2 * ν * ‖∑ i : Fin 3, H i i‖ ^ 2) t := by
  obtain ⟨hg, hmomentum⟩ := wholeSpaceThree_pressure_gradient_toLp_of_momentum
    (physicalH1Velocity uₜ) conv (ν • (∑ i : Fin 3, H i i)) ψ hm
  exact wholeSpaceThree_enstrophy_balance_of_scalar_pressure
    u uₜ t ν hu hsol H hH conv ψ hψ hp hg hmomentum

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_enstrophy_balance_of_ae_momentum

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA
open scoped ContDiff InnerProductSpace

theorem wholeSpaceThree_scalarGradient_sub_const (ψ : Space → ℝ)
    (x : Space) (hψ : DifferentiableAt ℝ ψ x) (c : ℝ) :
    scalarGradient (fun y => ψ y - c) x = scalarGradient ψ x := by
  have he : fderiv ℝ (fun y => ψ y - c) x = fderiv ℝ ψ x := by
    change fderiv ℝ (ψ - fun _ => c) x = _
    rw [fderiv_sub hψ (differentiableAt_const c)]
    simp
  simp only [scalarGradient, he]

/-- At each time slice the pressure may be normalized by a spatial
constant before applying the square-integrable pressure argument. -/
theorem wholeSpaceThree_enstrophy_balance_of_ae_momentum_normalized_pressure
    (u : ℝ → PhysicalH1) (uₜ : PhysicalH1) (t ν : ℝ) (hu : HasDerivAt u uₜ t)
    (hsol : Solenoidal (physicalH1Velocity (u t)))
    (H : Fin 3 → Fin 3 → SpatialL2)
    (hH : ∀ i, SpatialWeakGradient (physicalH1Gradient i (u t)) (H i))
    (conv : SpatialL2) (ψ : Space → ℝ) (hψ : ContDiff ℝ (∞ : WithTop ℕ∞) ψ)
    (c : ℝ) (hp : MemLp (fun x => ψ x - c) 2 volume)
    (hm : ∀ᵐ x ∂volume, physicalH1Velocity uₜ x + conv x + scalarGradient ψ x =
      (ν • (∑ i : Fin 3, H i i) : SpatialL2) x) :
    HasDerivAt (fun s => physicalH1Enstrophy (u s))
      (2 * inner ℝ (∑ i : Fin 3, H i i) conv - 2 * ν * ‖∑ i : Fin 3, H i i‖ ^ 2) t := by
  apply wholeSpaceThree_enstrophy_balance_of_ae_momentum
    u uₜ t ν hu hsol H hH conv (fun x => ψ x - c) (hψ.sub contDiff_const) hp
  filter_upwards [hm] with x hx
  rw [wholeSpaceThree_scalarGradient_sub_const ψ x (hψ.differentiable (by simp) x) c]
  exact hx

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_enstrophy_balance_of_ae_momentum_normalized_pressure

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA

theorem wholeSpaceThree_pressure_mixed_partials
    (ψ : Space → ℝ) (hψ : ContDiff ℝ 2 ψ) (x : Space) (i j : Fin 3) :
    fderiv ℝ (fun y => fderiv ℝ ψ y (coordinateVector i)) x (coordinateVector j) =
      fderiv ℝ (fun y => fderiv ℝ ψ y (coordinateVector j)) x (coordinateVector i) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (by norm_num)
  rw [fderiv_clm_apply (hd.differentiable one_ne_zero x) (differentiableAt_const (coordinateVector i)),
    fderiv_clm_apply (hd.differentiable one_ne_zero x) (differentiableAt_const (coordinateVector j))]
  simp only [fderiv_const_apply, add_apply, zero_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.map_zero, zero_add]
  exact hψ.contDiffAt.isSymmSndFDerivAt (by simp)
    (coordinateVector j) (coordinateVector i)

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_pressure_mixed_partials

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA

/-- The classical pressure gradient is curl-free in compact smooth tests
without a global integrability requirement on the scalar pressure. -/
theorem wholeSpaceThree_pressure_curl_compact_test
    (ψ : Space → ℝ) (hψ : ContDiff ℝ 2 ψ)
    (φ : CompactSmoothScalarTest) (i j : Fin 3) :
    (∫ x, fderiv ℝ φ.value x (coordinateVector j) * scalarGradient ψ x i) =
      ∫ x, fderiv ℝ φ.value x (coordinateVector i) * scalarGradient ψ x j := by
  let p (k : Fin 3) (x : Space) := fderiv ℝ ψ x (coordinateVector k)
  have hc (k : Fin 3) : ContDiff ℝ 1 (p k) :=
    (hψ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
  have parts (k l : Fin 3) :
      (∫ x, fderiv ℝ φ.value x (coordinateVector l) * p k x) =
        -(∫ x, φ.value x * fderiv ℝ (p k) x (coordinateVector l)) := by
    let e := coordinateVector l
    have hφ' : Continuous (fun x => fderiv ℝ φ.value x e) :=
      (φ.smooth.continuous_fderiv (by simp)).clm_apply continuous_const
    have hp' : Continuous (fun x => fderiv ℝ (p k) x e) :=
      ((hc k).continuous_fderiv (by norm_num)).clm_apply continuous_const
    have h₁ : Integrable (fun x => fderiv ℝ φ.value x e • p k x) volume :=
      (hφ'.smul (hc k).continuous).integrable_of_hasCompactSupport
        (φ.compact_support.fderiv_apply ℝ e).smul_right
    have h₂ : Integrable (fun x => φ.value x • fderiv ℝ (p k) x e) volume :=
      (φ.smooth.continuous.smul hp').integrable_of_hasCompactSupport φ.compact_support.smul_right
    have h₃ : Integrable (fun x => φ.value x • p k x) volume :=
      (φ.smooth.continuous.smul (hc k).continuous).integrable_of_hasCompactSupport
        φ.compact_support.smul_right
    have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable h₁ h₂ h₃
      (fun x _ => φ.smooth.differentiable (by simp) x)
      (fun x _ => (hc k).differentiable one_ne_zero x)
    simpa only [smul_eq_mul, neg_neg] using congrArg Neg.neg h.symm
  change (∫ x, fderiv ℝ φ.value x (coordinateVector j) * p i x) =
    ∫ x, fderiv ℝ φ.value x (coordinateVector i) * p j x
  rw [parts i j, parts j i]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => congrArg (φ.value x * ·)
    (wholeSpaceThree_pressure_mixed_partials ψ hψ x i j)

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_pressure_curl_compact_test

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA
open MethbokeAddon.QuasiFeffermanA.LeraySolenoidal
open scoped InnerProductSpace

/-- Each skew coordinate pair of a classical pressure gradient is
solenoidal whenever it is represented in the native L² space. -/
theorem wholeSpaceThree_pressure_skew_solenoidal
    (ψ : Space → ℝ) (hψ : ContDiff ℝ 2 ψ) (i j : Fin 3)
    (w : SpatialL2)
    (hw : (w : Space → Space) =ᵐ[volume] fun x =>
      scalarGradient ψ x i • EuclideanSpace.basisFun (Fin 3) ℝ j -
        scalarGradient ψ x j • EuclideanSpace.basisFun (Fin 3) ℝ i) :
    Solenoidal w := by
  apply (solenoidal_iff_testCLM w).mpr
  intro φ
  rw [solenoidalTestCLM_apply]
  have hc : Continuous (scalarGradient ψ) := by
    change Continuous (fun x => scalarGradient ψ x)
    simp only [wholeSpaceThree_scalarGradient_eq_gradient]
    exact (InnerProductSpace.toDual ℝ Space).symm.continuous.comp
      (hψ.continuous_fderiv (by norm_num))
  have hint (k l : Fin 3) :
      Integrable (fun x => fderiv ℝ φ.value x (coordinateVector l) * scalarGradient ψ x k)
        volume := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact ((φ.smooth.continuous_fderiv (by simp)).clm_apply continuous_const).mul
        (Continuous.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k) hc)
    · exact (φ.compact_support.fderiv_apply ℝ (coordinateVector l)).mul_right
  calc
    _ = ∫ x, fderiv ℝ φ.value x (coordinateVector j) * scalarGradient ψ x i -
        fderiv ℝ φ.value x (coordinateVector i) * scalarGradient ψ x j := by
      apply integral_congr_ae
      filter_upwards [hw] with x hx
      rw [hx, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_inner]
      exact congrArg₂ Sub.sub (mul_comm _ _) (mul_comm _ _)
    _ = 0 := by
      rw [integral_sub (hint i j) (hint j i),
        wholeSpaceThree_pressure_curl_compact_test ψ hψ φ i j, sub_self]

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_pressure_skew_solenoidal

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA
open MethbokeAddon.QuasiFeffermanA.LeraySolenoidal
open MethbokeAddon.QuasiFeffermanA.LerayMultiplier
open MethbokeAddon.QuasiFeffermanA.SixSectorNaturality
open QFA.Endpoints.Agmon (ComplexL2 ComplexVector)
open QFA.Endpoints.Representation QFA.LC001SpectralReduction
open scoped InnerProductSpace

set_option maxHeartbeats 600000 in
/-- An L² classical pressure gradient is killed by Leray with no
integrability assumption on the scalar pressure. -/
theorem wholeSpaceThree_leray_scalarGradient_eq_zero_of_gradient_memLp
    (ψ : Space → ℝ) (hψ : ContDiff ℝ 2 ψ)
    (hg : MemLp (scalarGradient ψ) 2 volume) :
    realLeray (hg.toLp (scalarGradient ψ)) = 0 := by
  let p := hg.toLp (scalarGradient ψ)
  change realLeray p = 0
  apply wholeSpaceThree_pressure_leray_zero_of_frequency_curl_zero
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  let A : Space →L[ℝ] Space :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i).smulRight (EuclideanSpace.basisFun (Fin 3) ℝ j) -
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) j).smulRight (EuclideanSpace.basisFun (Fin 3) ℝ i)
  let B : ComplexVector →L[ℂ] ComplexVector :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℂ) i).smulRight (EuclideanSpace.basisFun (Fin 3) ℂ j) -
    (PiLp.proj 2 (fun _ : Fin 3 => ℂ) j).smulRight (EuclideanSpace.basisFun (Fin 3) ℂ i)
  let w := A.compLpL 2 volume p
  have hw : Solenoidal w := by
    apply wholeSpaceThree_pressure_skew_solenoidal ψ hψ i j w
    filter_upwards [A.coeFn_compLpL p, hg.coeFn_toLp] with x hx hp
    rw [show w x = A (p x) from hx, show p x = scalarGradient ψ x from hp]
    rfl
  have hB : complexifyL2 w = B.compLpL 2 volume (complexifyL2 p) := by
    apply Lp.ext
    filter_upwards [complexifyL2_ae w, A.coeFn_compLpL p,
      B.coeFn_compLpL (complexifyL2 p), complexifyL2_ae p] with x h₁ h₂ h₃ h₄
    rw [h₁, show w x = A (p x) from h₂, h₃, h₄]
    apply PiLp.ext
    intro k
    simp [A, B, complexifyVectorLI_apply, PiLp.sub_apply, PiLp.smul_apply,
      EuclideanSpace.basisFun_apply, PiLp.single_apply]
    split_ifs <;> simp
  have hf := (solenoidal_iff_fourier_transverse w).mp hw
  rw [hB, fourier_compLpL] at hf
  filter_upwards [hf, B.coeFn_compLpL (𝓕 (complexifyL2 p))] with ξ hξ hcoe
  rw [hcoe] at hξ
  have hb (k : Fin 3) :
      inner ℂ (complexifyVectorLI ξ) (EuclideanSpace.basisFun (Fin 3) ℂ k) = (ξ k : ℂ) := by
    rw [← inner_conj_symm, EuclideanSpace.basisFun_inner, complexifyVectorLI_apply]
    simp
  change inner ℂ (complexifyVectorLI ξ)
    (((𝓕 (complexifyL2 p) : ComplexL2) ξ i) • EuclideanSpace.basisFun (Fin 3) ℂ j -
     ((𝓕 (complexifyL2 p) : ComplexL2) ξ j) • EuclideanSpace.basisFun (Fin 3) ℂ i) = 0 at hξ
  rw [inner_sub_right, inner_smul_right, inner_smul_right, hb, hb, sub_eq_zero] at hξ
  simpa only [mul_comm] using hξ.symm

theorem wholeSpaceThree_enstrophy_balance_of_ae_momentum_c2_pressure
    (u : ℝ → PhysicalH1) (uₜ : PhysicalH1) (t ν : ℝ) (hu : HasDerivAt u uₜ t)
    (hsol : Solenoidal (physicalH1Velocity (u t)))
    (H : Fin 3 → Fin 3 → SpatialL2)
    (hH : ∀ i, SpatialWeakGradient (physicalH1Gradient i (u t)) (H i))
    (conv : SpatialL2) (ψ : Space → ℝ) (hψ : ContDiff ℝ 2 ψ)
    (hm : ∀ᵐ x ∂volume, physicalH1Velocity uₜ x + conv x + scalarGradient ψ x =
      (ν • (∑ i : Fin 3, H i i) : SpatialL2) x) :
    HasDerivAt (fun s => physicalH1Enstrophy (u s))
      (2 * inner ℝ (∑ i : Fin 3, H i i) conv - 2 * ν * ‖∑ i : Fin 3, H i i‖ ^ 2) t := by
  obtain ⟨hg, hmomentum⟩ := wholeSpaceThree_pressure_gradient_toLp_of_momentum
    (physicalH1Velocity uₜ) conv (ν • (∑ i : Fin 3, H i i)) ψ hm
  refine wholeSpaceThree_enstrophy_balance_of_momentum u uₜ t ν hu H hH conv
    (hg.toLp (scalarGradient ψ)) hmomentum ?_
  have hL := wholeSpaceThree_laplacian_leray_fixed _ _ H hsol
    (physicalH1_weakGradient (u t)) hH
  rw [← hL, inner_realLeray_left,
    wholeSpaceThree_leray_scalarGradient_eq_zero_of_gradient_memLp ψ hψ hg, inner_zero_right]

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_leray_scalarGradient_eq_zero_of_gradient_memLp
#print axioms Mejor.Fourierman.wholeSpaceThree_enstrophy_balance_of_ae_momentum_c2_pressure

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA
open scoped InnerProductSpace

/-- On classical three-dimensional whole-space slices, the momentum
identity implies the cubic enstrophy inequality with a uniform viscosity-dependent constant. -/
theorem wholeSpaceThree_cubic_of_ae_momentum (ν : ℝ) (hν : 0 < ν) :
    ∃ k : ℝ, 0 ≤ k ∧
      ∀ (u : ℝ → PhysicalH1) (uₜ : PhysicalH1) (t : ℝ)
        (_ : HasDerivAt u uₜ t) (_ : Solenoidal (physicalH1Velocity (u t)))
        (v : Space → Space) (_ : ContDiff ℝ 1 v) (_ : ContDiff ℝ 1 (fderiv ℝ v))
        (_ : v =ᵐ[volume] (physicalH1Velocity (u t) : Space → Space))
        (_ : ∀ i : Fin 3, MemLp (fun x => fderiv ℝ v x (coordinateVector i)) 2 volume)
        (_ : ∀ i j : Fin 3, MemLp (fun x =>
          fderiv ℝ (fderiv ℝ v) x (coordinateVector i) (coordinateVector j)) 2 volume)
        (H : Fin 3 → Fin 3 → SpatialL2)
        (_ : ∀ i, SpatialWeakGradient (physicalH1Gradient i (u t)) (H i))
        (conv : SpatialL2)
        (_ : (conv : Space → Space) =ᵐ[volume] fun x => fderiv ℝ v x (v x))
        (_ : ((∑ i : Fin 3, H i i : SpatialL2) : Space → Space) =ᵐ[volume]
          fun x => ∑ i : Fin 3, fderiv ℝ (fderiv ℝ v) x (coordinateVector i) (coordinateVector i))
        (ψ : Space → ℝ) (_ : ContDiff ℝ 2 ψ),
        (∀ᵐ x ∂volume, physicalH1Velocity uₜ x + conv x + scalarGradient ψ x =
          (ν • (∑ i : Fin 3, H i i) : SpatialL2) x) →
        ∃ d : ℝ, HasDerivAt (fun s => physicalH1Enstrophy (u s)) d t ∧
          d ≤ k * physicalH1Enstrophy (u t) ^ 3 := by
  obtain ⟨k, hk, hcubic⟩ := wholeSpaceThree_cubic_of_enstrophy_balance ν hν
  refine ⟨k, hk, ?_⟩
  intro u uₜ t hu hsol v hv hD hvu h₁ h₂ H hH conv hconv hlap ψ hψ hm
  let L : SpatialL2 := ∑ i : Fin 3, H i i
  have hd := wholeSpaceThree_enstrophy_balance_of_ae_momentum_c2_pressure
    u uₜ t ν hu hsol H hH conv ψ hψ hm
  refine ⟨_, hd, hcubic v (u t) _ hv hD hvu h₁ h₂ ?_⟩
  have hnorm := eLpNorm_congr_ae (p := 2) hlap
  rw [← hnorm, ← Lp.norm_def]
  have hpair : inner ℝ L conv = ∫ x, inner ℝ (fderiv ℝ v x (v x))
      (∑ i : Fin 3, fderiv ℝ (fderiv ℝ v) x (coordinateVector i) (coordinateVector i)) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hconv, hlap] with x hc hl
    change inner ℝ (L x) (conv x) = _
    rw [show L x = _ from hl, hc, real_inner_comm]
  change 2 * inner ℝ L conv - 2 * ν * ‖L‖ ^ 2 + 2 * ν * ‖L‖ ^ 2 = _
  rw [sub_add_cancel, hpair]

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_cubic_of_ae_momentum

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA

/-- Classical square-integrable second derivatives give the native weak
Hessian of the existing H¹ slice and represent its Laplacian. -/
theorem wholeSpaceThree_native_hessian_of_classical_velocity
    (v : Space → Space) (u : PhysicalH1)
    (hv : ContDiff ℝ 1 v) (hv' : ContDiff ℝ 1 (fderiv ℝ v))
    (hvu : v =ᵐ[volume] (physicalH1Velocity u : Space → Space))
    (h₁ : ∀ i : Fin 3, MemLp (fun x => fderiv ℝ v x (coordinateVector i)) 2 volume)
    (h₂ : ∀ i j : Fin 3, MemLp (fun x =>
      fderiv ℝ (fderiv ℝ v) x (coordinateVector i) (coordinateVector j)) 2 volume) :
    ∃ H : Fin 3 → Fin 3 → SpatialL2,
      (∀ i, SpatialWeakGradient (physicalH1Gradient i u) (H i)) ∧
      (∀ i j, (H i j : Space → Space) =ᵐ[volume] fun x =>
        fderiv ℝ (fderiv ℝ v) x (coordinateVector j) (coordinateVector i)) ∧
      (((∑ i : Fin 3, H i i) : SpatialL2) : Space → Space) =ᵐ[volume]
        fun x => ∑ i : Fin 3, fderiv ℝ (fderiv ℝ v) x (coordinateVector i) (coordinateVector i) := by
  let V (i : Fin 3) (x : Space) := fderiv ℝ v x (coordinateVector i)
  let D (i j : Fin 3) (x : Space) :=
    fderiv ℝ (fderiv ℝ v) x (coordinateVector i) (coordinateVector j)
  have hc (i : Fin 3) : ContDiff ℝ 1 (V i) := hv'.clm_apply contDiff_const
  have hd (i j : Fin 3) (x : Space) : fderiv ℝ (V i) x (coordinateVector j) = D j i x := by
    change fderiv ℝ (fun y => fderiv ℝ v y (coordinateVector i)) x (coordinateVector j) = _
    rw [fderiv_clm_apply (hv'.differentiable one_ne_zero x)
      (differentiableAt_const (coordinateVector i))]
    simp [D, ContinuousLinearMap.flip_apply]
  have hL2 (i j : Fin 3) : MemLp (fun x => fderiv ℝ (V i) x (coordinateVector j)) 2 volume := by
    simpa only [hd] using h₂ j i
  choose W hW hDW using fun i : Fin 3 =>
    wholeSpaceThree_exists_nativeH1 (V i) (hc i) (h₁ i) (hL2 i)
  let H (i j : Fin 3) := physicalH1Gradient j (W i)
  have hG (i : Fin 3) : physicalH1Velocity (W i) = physicalH1Gradient i u :=
    Lp.ext ((hW i).symm.trans (wholeSpaceThree_native_gradient_of_classical_velocity v u hv hvu h₁ i))
  have hweak (i : Fin 3) : SpatialWeakGradient (physicalH1Gradient i u) (H i) := by
    rw [← hG]
    exact physicalH1_weakGradient (W i)
  have hAE (i j : Fin 3) : (H i j : Space → Space) =ᵐ[volume] D j i := by
    simpa only [hd] using (hDW i j).symm
  refine ⟨H, hweak, hAE, ?_⟩
  filter_upwards [ae_all_iff.mpr (fun i => hAE i i),
    Lp.coeFn_finsetSum Finset.univ (fun i : Fin 3 => H i i)] with x heq hsum
  change (∑ i : Fin 3, H i i) x = ∑ i : Fin 3, D i i x
  rw [show (∑ i : Fin 3, H i i) x = ∑ i : Fin 3, H i i x from hsum]
  exact Finset.sum_congr rfl fun i _ => heq i

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_native_hessian_of_classical_velocity

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA

theorem wholeSpaceThree_convection_memLp
    (v : Space → Space) (u : PhysicalH1)
    (hv : ContDiff ℝ 1 v) (hD : ContDiff ℝ 1 (fderiv ℝ v))
    (hvu : v =ᵐ[volume] (physicalH1Velocity u : Space → Space))
    (h₁ : ∀ i : Fin 3, MemLp (fun x => fderiv ℝ v x (coordinateVector i)) 2 volume)
    (h₂ : ∀ i j : Fin 3, MemLp (fun x =>
      fderiv ℝ (fderiv ℝ v) x (coordinateVector i) (coordinateVector j)) 2 volume) :
    MemLp (fun x => fderiv ℝ v x (v x)) 2 volume := by
  have hv₂ : MemLp v 2 volume := (Lp.memLp (physicalH1Velocity u)).ae_eq hvu.symm
  obtain ⟨K₁, hK₁⟩ := wholeSpaceThree_L6_of_finite_energy (F := Space)
  obtain ⟨K₂, hK₂⟩ := wholeSpaceThree_derivative_L3
  have henergy := wholeSpaceThree_fderiv_L2_sq_le_enstrophy
    (EuclideanSpace.basisFun (Fin 3) ℝ) v u hv
    (fun j => by simpa only [EuclideanSpace.basisFun_apply, coordinateVector] using
      wholeSpaceThree_native_gradient_of_classical_velocity v u hv hvu h₁ j)
  have hA : eLpNorm (fderiv ℝ v) 2 volume ≠ ∞ := by
    intro ht
    rw [ht, ENNReal.top_pow (by decide : (2 : ℕ) ≠ 0)] at henergy
    exact ENNReal.ofReal_ne_top (top_unique henergy)
  obtain ⟨H, _, _, hlap⟩ := wholeSpaceThree_native_hessian_of_classical_velocity
    v u hv hD hvu h₁ h₂
  have hB : eLpNorm (fderiv ℝ (fderiv ℝ v)) 2 volume < ∞ := by
    refine (wholeSpaceThree_classical_hessian_L2_le_laplacian v hv hD hv₂ h₁ h₂).trans_lt ?_
    rw [← eLpNorm_congr_ae (p := 2) hlap]
    exact (Lp.memLp (∑ i : Fin 3, H i i)).eLpNorm_lt_top
  have hv6 := (hK₁ v hv hv₂.eLpNorm_ne_top).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top hA.lt_top)
  have hD3 := (hK₂ v hD hA).trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hA)
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.mul_lt_top ENNReal.coe_lt_top hB).ne))
  have h₃₆ : ENNReal.HolderTriple (3 : ℝ≥0∞) 6 2 := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (by simp [ENNReal.add_eq_top, ENNReal.inv_eq_top])
      (by simp [ENNReal.inv_eq_top])).mp
    rw [ENNReal.toReal_add (by simp [ENNReal.inv_eq_top]) (by simp [ENNReal.inv_eq_top])]
    norm_num⟩
  refine ⟨(hD.continuous.clm_apply hv.continuous).aestronglyMeasurable, ?_⟩
  have hbound := eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm
    (μ := volume) (p := 3) (q := 6) (r := 2) (hpqr := h₃₆)
    hD.continuous.aestronglyMeasurable hv.continuous.aestronglyMeasurable
    (fun (A : Space →L[ℝ] Space) (y : Space) => A y) 1
    (Filter.Eventually.of_forall fun x => by
      simpa only [NNReal.coe_one, one_mul] using (fderiv ℝ v x).le_opNorm (v x))
  simpa only [ENNReal.coe_one, one_mul] using hbound.trans_lt
    (by simpa only [ENNReal.coe_one, one_mul] using ENNReal.mul_lt_top hD3 hv6)

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_convection_memLp

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA

/-- The classical spatial momentum equation gives the cubic enstrophy
bound on the same differentiable native H¹ trajectory. -/
theorem wholeSpaceThree_cubic_of_classical_momentum (ν : ℝ) (hν : 0 < ν) :
    ∃ k : ℝ, 0 ≤ k ∧
      ∀ (u : ℝ → PhysicalH1) (uₜ : PhysicalH1) (t : ℝ)
        (_ : HasDerivAt u uₜ t) (_ : Solenoidal (physicalH1Velocity (u t)))
        (v : Space → Space) (_ : ContDiff ℝ 1 v) (_ : ContDiff ℝ 1 (fderiv ℝ v))
        (_ : v =ᵐ[volume] (physicalH1Velocity (u t) : Space → Space))
        (_ : ∀ i : Fin 3, MemLp (fun x => fderiv ℝ v x (coordinateVector i)) 2 volume)
        (_ : ∀ i j : Fin 3, MemLp (fun x =>
          fderiv ℝ (fderiv ℝ v) x (coordinateVector i) (coordinateVector j)) 2 volume)
        (ψ : Space → ℝ) (_ : ContDiff ℝ 2 ψ),
        (∀ᵐ x ∂volume, physicalH1Velocity uₜ x + fderiv ℝ v x (v x) + scalarGradient ψ x =
          ν • ∑ i : Fin 3, fderiv ℝ (fderiv ℝ v) x (coordinateVector i) (coordinateVector i)) →
        ∃ d : ℝ, HasDerivAt (fun s => physicalH1Enstrophy (u s)) d t ∧
          d ≤ k * physicalH1Enstrophy (u t) ^ 3 := by
  obtain ⟨k, hk, hcubic⟩ := wholeSpaceThree_cubic_of_ae_momentum ν hν
  refine ⟨k, hk, ?_⟩
  intro u uₜ t hu hsol v hv hD hvu h₁ h₂ ψ hψ hm
  obtain ⟨H, hH, _, hlap⟩ := wholeSpaceThree_native_hessian_of_classical_velocity
    v (u t) hv hD hvu h₁ h₂
  let L : SpatialL2 := ∑ i : Fin 3, H i i
  have hc := wholeSpaceThree_convection_memLp v (u t) hv hD hvu h₁ h₂
  let conv := hc.toLp (fun x => fderiv ℝ v x (v x))
  refine hcubic u uₜ t hu hsol v hv hD hvu h₁ h₂ H hH conv hc.coeFn_toLp hlap ψ hψ ?_
  filter_upwards [hc.coeFn_toLp, hlap, Lp.coeFn_smul ν L, hm] with x hconv hL hνL hx
  change physicalH1Velocity uₜ x + conv x + scalarGradient ψ x = (ν • L) x
  rw [show (ν • L) x = ν • L x from hνL, show L x = _ from hL,
    show conv x = _ from hconv]
  exact hx

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_cubic_of_classical_momentum

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA
open QFA.Endpoints.Agmon (ComplexL2)
open QFA.Endpoints.Representation QFA.LC001SpectralReduction
open scoped InnerProductSpace

/-- Finite Fourier budget gives a uniform enstrophy bound on the same
classical whole-space trajectory up to its proposed continuation time. -/
theorem wholeSpaceThree_enstrophy_bounded_of_classical_momentum
    (ν : ℝ) (hν : 0 < ν) (u U : ℝ → PhysicalH1)
    (v : ℝ → Space → Space) (ψ : ℝ → Space → ℝ)
    {a T : ℝ} (ha : 0 ≤ a)
    (hu : ContinuousOn u (Set.Ico a T)) (hU : ContinuousOn U (Set.Ico a T))
    (hderiv : ∀ t ∈ Set.Ioo a T, HasDerivAt u (U t) t)
    (hslice : ∀ t ∈ Set.Ioo a T,
      Solenoidal (physicalH1Velocity (u t)) ∧
      ContDiff ℝ 1 (v t) ∧ ContDiff ℝ 1 (fderiv ℝ (v t)) ∧
      v t =ᵐ[volume] (physicalH1Velocity (u t) : Space → Space) ∧
      (∀ i : Fin 3, MemLp (fun x => fderiv ℝ (v t) x (coordinateVector i)) 2 volume) ∧
      (∀ i j : Fin 3, MemLp (fun x =>
        fderiv ℝ (fderiv ℝ (v t)) x (coordinateVector i) (coordinateVector j)) 2 volume) ∧
      ContDiff ℝ 2 (ψ t) ∧
      (∀ᵐ x ∂volume,
        physicalH1Velocity (U t) x + fderiv ℝ (v t) x (v t x) + scalarGradient (ψ t) x =
          ν • ∑ i : Fin 3, fderiv ℝ (fderiv ℝ (v t)) x (coordinateVector i) (coordinateVector i)))
    (hbudget : (∫⁻ t in Set.Ioo 0 T,
      (∫⁻ ξ : Space, ENNReal.ofReal (‖ξ‖ ^ 2) *
        ENNReal.ofReal (‖(𝓕 (complexifyL2 (physicalH1Velocity (u t))) : ComplexL2) ξ‖ ^ 2)) ^ 2) < ∞) :
    ∃ B : ℝ, ∀ b ∈ Set.Ico a T, physicalH1Enstrophy (u b) ≤ B := by
  obtain ⟨k, hk, hcubic⟩ := wholeSpaceThree_cubic_of_classical_momentum ν hν
  let D (t : ℝ) := 2 * ∑ j : Fin 3,
    inner ℝ (physicalH1Gradient j (u t)) (physicalH1Gradient j (U t))
  have hg (z : ℝ → PhysicalH1) (hz : ContinuousOn z (Set.Ico a T)) (j : Fin 3) :
      ContinuousOn (fun t => physicalH1Gradient j (z t)) (Set.Ico a T) :=
    (physicalH1Gradient j).continuous.comp_continuousOn hz
  have hy : ContinuousOn (fun t => physicalH1Enstrophy (u t)) (Set.Ico a T) := by
    unfold physicalH1Enstrophy
    exact continuousOn_finsetSum _ fun j _ => (hg u hu j).norm.pow 2
  have hd : ContinuousOn D (Set.Ico a T) := by
    exact continuousOn_const.mul (continuousOn_finsetSum _ fun j _ =>
      (hg u hu j).inner (hg U hU j))
  have hD (t) (ht : t ∈ Set.Ioo a T) :
      HasDerivAt (fun s => physicalH1Enstrophy (u s)) (D t) t :=
    wholeSpaceThree_enstrophy_hasDerivAt u (U t) t (hderiv t ht)
  refine wholeSpaceThree_enstrophy_bounded_of_fourier_cubic u D ha hk hy hd hD ?_ hbudget
  intro t ht
  obtain ⟨hs, hv, hv', hrep, h₁, h₂, hp, hm⟩ := hslice t ht
  obtain ⟨d, hd', hle⟩ := hcubic u (U t) t (hderiv t ht) hs
    (v t) hv hv' hrep h₁ h₂ (ψ t) hp hm
  rw [(hD t ht).unique hd']
  exact hle

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_enstrophy_bounded_of_classical_momentum

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA
open QFA.Endpoints.Agmon (ComplexL2)
open QFA.Endpoints.Representation QFA.LC001SpectralReduction

/-- Uniform kinetic energy and a finite Fourier budget bound the full
native H¹ norm on the classical front. -/
theorem wholeSpaceThree_H1_norm_bounded_of_classical_momentum
    (ν : ℝ) (hν : 0 < ν) (u U : ℝ → PhysicalH1)
    (v : ℝ → Space → Space) (ψ : ℝ → Space → ℝ)
    {a T : ℝ} (ha : 0 ≤ a)
    (hu : ContinuousOn u (Set.Ico a T)) (hU : ContinuousOn U (Set.Ico a T))
    (hderiv : ∀ t ∈ Set.Ioo a T, HasDerivAt u (U t) t)
    (hslice : ∀ t ∈ Set.Ioo a T,
      Solenoidal (physicalH1Velocity (u t)) ∧
      ContDiff ℝ 1 (v t) ∧ ContDiff ℝ 1 (fderiv ℝ (v t)) ∧
      v t =ᵐ[volume] (physicalH1Velocity (u t) : Space → Space) ∧
      (∀ i : Fin 3, MemLp (fun x => fderiv ℝ (v t) x (coordinateVector i)) 2 volume) ∧
      (∀ i j : Fin 3, MemLp (fun x =>
        fderiv ℝ (fderiv ℝ (v t)) x (coordinateVector i) (coordinateVector j)) 2 volume) ∧
      ContDiff ℝ 2 (ψ t) ∧
      (∀ᵐ x ∂volume,
        physicalH1Velocity (U t) x + fderiv ℝ (v t) x (v t x) + scalarGradient (ψ t) x =
          ν • ∑ i : Fin 3, fderiv ℝ (fderiv ℝ (v t)) x (coordinateVector i) (coordinateVector i)))
    (E : ℝ) (henergy : ∀ t ∈ Set.Ico a T, physicalH1Energy (u t) ≤ E)
    (hbudget : (∫⁻ t in Set.Ioo 0 T,
      (∫⁻ ξ : Space, ENNReal.ofReal (‖ξ‖ ^ 2) *
        ENNReal.ofReal (‖(𝓕 (complexifyL2 (physicalH1Velocity (u t))) : ComplexL2) ξ‖ ^ 2)) ^ 2) < ∞) :
    ∃ B : ℝ, ∀ b ∈ Set.Ico a T, ‖u b‖ ^ 2 ≤ B := by
  obtain ⟨B, hB⟩ := wholeSpaceThree_enstrophy_bounded_of_classical_momentum
    ν hν u U v ψ ha hu hU hderiv hslice hbudget
  exact ⟨E + B, fun t ht => physicalH1_norm_sq_le_of_energy_enstrophy (u t) (henergy t ht) (hB t ht)⟩

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_H1_norm_bounded_of_classical_momentum

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA

/-- The squared heat amplitude gains one spatial derivative in the
whole-space Fourier energy, with inverse-time loss. -/
theorem wholeSpaceThree_heat_weight_le (a r : ℝ) (ha : 0 < a) :
    r ^ 2 * Real.exp (-(a * r ^ 2)) ≤ a⁻¹ := by
  have h : a * r ^ 2 ≤ Real.exp (a * r ^ 2) := by
    linarith [Real.add_one_le_exp (a * r ^ 2)]
  have hm := mul_le_mul_of_nonneg_right h (Real.exp_pos (-(a * r ^ 2))).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
  rw [← one_div, le_div_iff₀ ha]
  nlinarith only [hm]

/-- The multiplier estimate integrated over the actual continuous
frequency space, in the same normalization as the native enstrophy. -/
theorem wholeSpaceThree_heat_weighted_lintegral_le (a : ℝ) (ha : 0 < a)
    (ρ : Space → ℝ≥0∞) :
    (∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ 2 * Real.exp (-(a * ‖ξ‖ ^ 2))) * ρ ξ) ≤
      ENNReal.ofReal a⁻¹ * (∫⁻ ξ, ρ ξ) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun ξ =>
    mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (wholeSpaceThree_heat_weight_le a ‖ξ‖ ha)) bot_le

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_heat_weighted_lintegral_le

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA
open QFA.Endpoints.Agmon (ComplexL2)

private theorem wholeSpaceThree_heat_memLp (t : ℝ) (ht : 0 ≤ t) (f : ComplexL2) :
    MemLp (fun ξ : Space => Real.exp (-(t * ‖ξ‖ ^ 2)) • f ξ) 2 volume := by
  refine (Lp.memLp f).of_le
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)).neg).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable f)) (Filter.Eventually.of_forall fun ξ => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht (sq_nonneg _))))

/-- The heat multiplier acts on actual continuous-frequency L² classes. -/
noncomputable def wholeSpaceThreeHeatFrequency (t : ℝ) (ht : 0 ≤ t) (f : ComplexL2) : ComplexL2 :=
  (wholeSpaceThree_heat_memLp t ht f).toLp _

theorem wholeSpaceThree_heat_frequency_ae (t : ℝ) (ht : 0 ≤ t) (f : ComplexL2) :
    (fun ξ : Space => wholeSpaceThreeHeatFrequency t ht f ξ) =ᵐ[volume]
      fun ξ => Real.exp (-(t * ‖ξ‖ ^ 2)) • f ξ :=
  MemLp.coeFn_toLp _

theorem wholeSpaceThree_heat_frequency_norm_le (t : ℝ) (ht : 0 ≤ t) (f : ComplexL2) :
    ‖wholeSpaceThreeHeatFrequency t ht f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [wholeSpaceThree_heat_frequency_ae t ht f] with ξ h
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht (sq_nonneg _))))

theorem wholeSpaceThree_heat_frequency_zero (f : ComplexL2) :
    wholeSpaceThreeHeatFrequency 0 le_rfl f = f := by
  apply Lp.ext
  filter_upwards [wholeSpaceThree_heat_frequency_ae 0 le_rfl f] with ξ h
  simpa using h

theorem wholeSpaceThree_heat_frequency_add
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (f : ComplexL2) :
    wholeSpaceThreeHeatFrequency (s + t) (add_nonneg hs ht) f =
      wholeSpaceThreeHeatFrequency s hs (wholeSpaceThreeHeatFrequency t ht f) := by
  apply Lp.ext
  filter_upwards [wholeSpaceThree_heat_frequency_ae (s + t) (add_nonneg hs ht) f,
    wholeSpaceThree_heat_frequency_ae s hs (wholeSpaceThreeHeatFrequency t ht f),
    wholeSpaceThree_heat_frequency_ae t ht f] with ξ ha hb hc
  rw [ha, hb, hc, smul_smul, ← Real.exp_add]
  congr 2
  ring

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_heat_frequency_add

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA
open QFA.Endpoints.Agmon (ComplexL2)

theorem wholeSpaceThree_heat_frequency_first_moment
    (t : ℝ) (ht : 0 < t) (f : ComplexL2) :
    (∫⁻ ξ : Space, ENNReal.ofReal
      (‖ξ‖ ^ 2 * ‖wholeSpaceThreeHeatFrequency t ht.le f ξ‖ ^ 2)) ≤
      ENNReal.ofReal (2 * t)⁻¹ * eLpNorm f 2 volume ^ 2 := by
  rw [eLpNorm_two_sq_eq_lintegral_norm_sq]
  calc
    _ = ∫⁻ ξ : Space,
        ENNReal.ofReal (‖ξ‖ ^ 2 * Real.exp (-((2 * t) * ‖ξ‖ ^ 2))) *
          ENNReal.ofReal (‖f ξ‖ ^ 2) := by
      apply lintegral_congr_ae
      filter_upwards [wholeSpaceThree_heat_frequency_ae t ht.le f] with ξ h
      rw [h, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        mul_pow, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [pow_two (Real.exp (-(t * ‖ξ‖ ^ 2))), ← Real.exp_add]
      rw [show -(t * ‖ξ‖ ^ 2) + -(t * ‖ξ‖ ^ 2) = -((2 * t) * ‖ξ‖ ^ 2) by ring]
    _ ≤ _ := wholeSpaceThree_heat_weighted_lintegral_le (2 * t) (by positivity) _

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_heat_frequency_first_moment

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA
open QFA.Endpoints.Agmon (ComplexL2 ComplexVector)
open scoped InnerProductSpace

theorem wholeSpaceThree_heat_frequency_direction_memLp
    (t : ℝ) (ht : 0 < t) (f : ComplexL2) (e : Space) :
    MemLp (fun ξ : Space => ((2 * Real.pi * Complex.I) * (inner ℝ ξ e : ℂ)) •
      wholeSpaceThreeHeatFrequency t ht.le f ξ) 2 volume := by
  let g := wholeSpaceThreeHeatFrequency t ht.le f
  let radial (ξ : Space) := ‖ξ‖ • g ξ
  have hr : MemLp radial 2 volume := by
    refine ⟨continuous_norm.aestronglyMeasurable.smul (Lp.aestronglyMeasurable g), ?_⟩
    have hf : eLpNorm f 2 volume < ∞ := (Lp.memLp f).eLpNorm_lt_top
    have hb : (eLpNorm radial 2 volume) ^ 2 < ∞ := by
      have hfinite : ENNReal.ofReal (2 * t)⁻¹ * eLpNorm f 2 volume ^ 2 < ∞ :=
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top hf)
      refine lt_of_le_of_lt ?_ hfinite
      have h := wholeSpaceThree_heat_frequency_first_moment t ht f
      rw [eLpNorm_two_sq_eq_lintegral_norm_sq]
      simpa only [radial, norm_smul, norm_norm, mul_pow] using h
    by_contra ht'
    rw [not_lt_top_iff.mp ht', ENNReal.top_pow (by decide : (2 : ℕ) ≠ 0)] at hb
    exact (lt_irrefl _ hb)
  let K := ‖(2 * Real.pi * Complex.I : ℂ)‖ * ‖e‖
  have hm : MemLp (fun ξ => K • radial ξ) 2 volume := hr.const_smul K
  refine hm.of_le ?_ (Filter.Eventually.of_forall fun ξ => ?_)
  · have hcont : Continuous (fun ξ : Space =>
        (2 * Real.pi * Complex.I : ℂ) * (inner ℝ ξ e : ℂ)) :=
      continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const))
    exact hcont.aestronglyMeasurable.smul (Lp.aestronglyMeasurable g)
  · change ‖((2 * Real.pi * Complex.I : ℂ) * (inner ℝ ξ e : ℂ)) • g ξ‖ ≤
      ‖K • (‖ξ‖ • g ξ)‖
    have hK : 0 ≤ K := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [norm_smul, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs (inner ℝ ξ e),
      norm_smul, Real.norm_eq_abs K, abs_of_nonneg hK, norm_smul, norm_norm]
    calc
      _ ≤ ‖(2 * Real.pi * Complex.I : ℂ)‖ * (‖ξ‖ * ‖e‖) * ‖g ξ‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ξ e) (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by dsimp [K]; ring

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_heat_frequency_direction_memLp

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA
open MethbokeAddon.QuasiFeffermanA.RealFourier
open QFA.Endpoints.Agmon (ComplexL2 ComplexVector)
open QFA.Endpoints.Representation QFA.LC001SpectralReduction
open scoped InnerProductSpace

theorem wholeSpaceThree_heat_frequency_hermitian
    (t : ℝ) (ht : 0 ≤ t) (f : ComplexL2) (hf : hermitianL2CLM f = f) :
    hermitianL2CLM (wholeSpaceThreeHeatFrequency t ht f) =
      wholeSpaceThreeHeatFrequency t ht f := by
  let g := wholeSpaceThreeHeatFrequency t ht f
  apply Lp.ext
  filter_upwards [hermitianL2_ae g, hermitianL2_ae f,
    wholeSpaceThree_heat_frequency_ae t ht f,
    ae_neg_of_ae (wholeSpaceThree_heat_frequency_ae t ht f)] with ξ h₁ h₂ h₃ h₄
  rw [hf] at h₂
  rw [h₁, h₄, h₃, norm_neg, map_smul, ← h₂]

theorem wholeSpaceThree_direction_frequency_hermitian
    (f g : ComplexL2) (e : Space) (hf : hermitianL2CLM f = f)
    (hg : (g : Space → ComplexVector) =ᵐ[volume] fun ξ =>
      ((2 * Real.pi * Complex.I) * (inner ℝ ξ e : ℂ)) • f ξ) :
    hermitianL2CLM g = g := by
  apply Lp.ext
  filter_upwards [hermitianL2_ae g, hermitianL2_ae f, hg, ae_neg_of_ae hg]
    with ξ h₁ h₂ h₃ h₄
  rw [hf] at h₂
  rw [h₁, h₄, h₃, conjugateVectorLI_smul, ← h₂]
  congr 1
  have htwo : (starRingEnd ℂ) 2 = 2 := by
    simpa only [Nat.cast_ofNat] using map_natCast (starRingEnd ℂ) 2
  simp [inner_neg_left, htwo]

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_heat_frequency_hermitian
#print axioms Mejor.Fourierman.wholeSpaceThree_direction_frequency_hermitian

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA
open MethbokeAddon.QuasiFeffermanA.H1Fourier
open MethbokeAddon.QuasiFeffermanA.RealFourier
open MethbokeAddon.QuasiFeffermanA.LeraySolenoidal
open QFA.Endpoints.Agmon (ComplexL2 ComplexVector)
open QFA.Endpoints.Representation QFA.LC001SpectralReduction
open scoped InnerProductSpace

/-- Positive-time heat smoothing of a real datum produces the actual
physical H¹ state. It preserves solenoidality of the datum. -/
theorem wholeSpaceThree_exists_nativeH1_heat
    (t : ℝ) (ht : 0 < t) (v : SpatialL2) :
    ∃ u : PhysicalH1,
      𝓕 (complexifyL2 (physicalH1Velocity u)) =
        wholeSpaceThreeHeatFrequency t ht.le (𝓕 (complexifyL2 v)) ∧
      (Solenoidal v → Solenoidal (physicalH1Velocity u)) := by
  let f : ComplexL2 := 𝓕 (complexifyL2 v)
  let g := wholeSpaceThreeHeatFrequency t ht.le f
  have hg := wholeSpaceThree_heat_frequency_hermitian t ht.le f (hermitian_fourier_complexify v)
  obtain ⟨w, hw⟩ := (exists_fourier_complexify_iff_hermitian_eq g).mpr hg
  let F (i : Fin 3) (ξ : Space) :=
    ((2 * Real.pi * Complex.I) * (inner ℝ ξ (coordinateVector i) : ℂ)) • g ξ
  have hm (i : Fin 3) : MemLp (F i) 2 volume :=
    wholeSpaceThree_heat_frequency_direction_memLp t ht f (coordinateVector i)
  let d (i : Fin 3) : ComplexL2 := (hm i).toLp (F i)
  have he (i : Fin 3) : hermitianL2CLM (d i) = d i :=
    wholeSpaceThree_direction_frequency_hermitian g (d i) (coordinateVector i) hg (hm i).coeFn_toLp
  choose G hG using fun i : Fin 3 =>
    (exists_fourier_complexify_iff_hermitian_eq (d i)).mpr (he i)
  have hweak : SpatialWeakGradient w G := by
    apply (spatialWeakGradient_iff_fourier_ae w G).mpr
    rw [hw, ae_all_iff]
    intro i
    rw [hG i]
    exact (hm i).coeFn_toLp
  refine ⟨physicalH1OfWeakGradient w G hweak, hw, ?_⟩
  intro hv
  change Solenoidal w
  apply (solenoidal_iff_fourier_transverse w).mpr
  rw [hw]
  filter_upwards [(solenoidal_iff_fourier_transverse v).mp hv,
    wholeSpaceThree_heat_frequency_ae t ht.le f] with ξ hzero hheat
  rw [show g ξ = Real.exp (-(t * ‖ξ‖ ^ 2)) • f ξ from hheat]
  change inner ℂ (complexifyVectorLI ξ) (((Real.exp (-(t * ‖ξ‖ ^ 2)) : ℝ) : ℂ) • f ξ) = 0
  rw [inner_smul_right]
  exact mul_eq_zero_of_right _ hzero

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_exists_nativeH1_heat

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA
open QFA.Endpoints.Agmon (ComplexL2)
open QFA.Endpoints.Representation QFA.LC001SpectralReduction

/-- The physical H¹ norm after positive heat time is controlled solely
by the original real L² datum. -/
theorem wholeSpaceThree_nativeH1_heat_norm_sq_le
    (t : ℝ) (ht : 0 < t) (v : SpatialL2) (u : PhysicalH1)
    (hu : 𝓕 (complexifyL2 (physicalH1Velocity u)) =
      wholeSpaceThreeHeatFrequency t ht.le (𝓕 (complexifyL2 v))) :
    ‖u‖ ^ 2 ≤ (1 + (4 * Real.pi ^ 2) * (2 * t)⁻¹) * ‖v‖ ^ 2 := by
  let f : ComplexL2 := 𝓕 (complexifyL2 v)
  have he : ‖physicalH1Velocity u‖ ≤ ‖v‖ := by
    calc
      _ = ‖(𝓕 (complexifyL2 (physicalH1Velocity u)) : ComplexL2)‖ := by
        rw [Lp.norm_fourier_eq, complexifyL2_norm]
      _ ≤ ‖f‖ := by rw [hu]; exact wholeSpaceThree_heat_frequency_norm_le t ht.le f
      _ = _ := by dsimp [f]; rw [Lp.norm_fourier_eq, complexifyL2_norm]
  have hY : physicalH1Enstrophy u ≤ (4 * Real.pi ^ 2) * (2 * t)⁻¹ * ‖v‖ ^ 2 := by
    have h := wholeSpaceThree_enstrophy_eq_fourier_lintegral u
    rw [hu] at h
    simp_rw [← ENNReal.ofReal_mul (sq_nonneg ‖(_ : Space)‖)] at h
    have hle := mul_le_mul_of_nonneg_left (wholeSpaceThree_heat_frequency_first_moment t ht f)
      (a := ENNReal.ofReal (4 * Real.pi ^ 2)) bot_le
    rw [← h] at hle
    have hfinite : ENNReal.ofReal (4 * Real.pi ^ 2) *
        (ENNReal.ofReal (2 * t)⁻¹ * eLpNorm f 2 volume ^ 2) ≠ ∞ :=
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.pow_lt_top (Lp.memLp f).eLpNorm_lt_top))).ne
    have hb := ENNReal.toReal_mono hfinite hle
    simp only [ENNReal.toReal_ofReal (physicalH1Enstrophy_nonneg _), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (show 0 ≤ 4 * Real.pi ^ 2 by positivity),
      ENNReal.toReal_ofReal (show 0 ≤ (2 * t)⁻¹ by positivity), ENNReal.toReal_pow,
      ← Lp.norm_def] at hb
    rw [mul_assoc]
    simpa only [f, Lp.norm_fourier_eq, complexifyL2_norm] using hb
  rw [physicalH1_norm_sq_eq_energy_add_enstrophy, add_mul, one_mul]
  change ‖physicalH1Velocity u‖ ^ 2 + physicalH1Enstrophy u ≤ _
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) he 2) hY

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_nativeH1_heat_norm_sq_le

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA
open QFA.Endpoints.Agmon (ComplexL2 ComplexVector)

noncomputable def wholeSpaceThreeHeatFrequencyCLM (t : ℝ) (ht : 0 ≤ t) :
    ComplexL2 →L[ℂ] ComplexL2 :=
  ({ toFun := wholeSpaceThreeHeatFrequency t ht
     map_add' := fun f g => by
       apply Lp.ext
       filter_upwards [wholeSpaceThree_heat_frequency_ae t ht (f + g),
         wholeSpaceThree_heat_frequency_ae t ht f, wholeSpaceThree_heat_frequency_ae t ht g,
         Lp.coeFn_add f g, Lp.coeFn_add (wholeSpaceThreeHeatFrequency t ht f)
           (wholeSpaceThreeHeatFrequency t ht g)] with ξ h₁ h₂ h₃ h₄ h₅
       rw [h₁, h₅, Pi.add_apply, h₂, h₃, h₄, Pi.add_apply, smul_add]
     map_smul' := fun c f => by
       apply Lp.ext
       filter_upwards [wholeSpaceThree_heat_frequency_ae t ht (c • f),
         wholeSpaceThree_heat_frequency_ae t ht f, Lp.coeFn_smul c f,
         Lp.coeFn_smul c (wholeSpaceThreeHeatFrequency t ht f)] with ξ h₁ h₂ h₃ h₄
       rw [RingHom.id_apply, h₁, h₄, Pi.smul_apply, h₂, h₃, Pi.smul_apply, smul_comm] } :
       ComplexL2 →ₗ[ℂ] ComplexL2).mkContinuous 1
    (fun f => by
      change ‖wholeSpaceThreeHeatFrequency t ht f‖ ≤ 1 * ‖f‖
      simpa only [one_mul] using wholeSpaceThree_heat_frequency_norm_le t ht f)

@[simp] theorem wholeSpaceThree_heat_frequencyCLM_apply
    (t : ℝ) (ht : 0 ≤ t) (f : ComplexL2) :
    wholeSpaceThreeHeatFrequencyCLM t ht f = wholeSpaceThreeHeatFrequency t ht f := rfl

theorem wholeSpaceThree_heat_frequencyCLM_norm_le (t : ℝ) (ht : 0 ≤ t) :
    ‖wholeSpaceThreeHeatFrequencyCLM t ht‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  simpa only [wholeSpaceThree_heat_frequencyCLM_apply, one_mul] using
    wholeSpaceThree_heat_frequency_norm_le t ht f

/-- The physical heat operator is Fourier conjugation of the bounded multiplier. -/
noncomputable def wholeSpaceThreeHeatCLM (t : ℝ) (ht : 0 ≤ t) :
    ComplexL2 →L[ℂ] ComplexL2 :=
  let F := Lp.fourierTransformₗᵢ Space ComplexVector
  F.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((wholeSpaceThreeHeatFrequencyCLM t ht).comp F.toContinuousLinearEquiv.toContinuousLinearMap)

theorem wholeSpaceThree_fourier_heatCLM
    (t : ℝ) (ht : 0 ≤ t) (f : ComplexL2) :
    𝓕 (wholeSpaceThreeHeatCLM t ht f) = wholeSpaceThreeHeatFrequency t ht (𝓕 f) := by
  exact (Lp.fourierTransformₗᵢ Space ComplexVector).apply_symm_apply _

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_fourier_heatCLM

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA
open MethbokeAddon.QuasiFeffermanA.RealFourier
open QFA.Endpoints.Agmon (ComplexL2 ComplexVector)
open QFA.Endpoints.Representation QFA.LC001SpectralReduction

/-- The real physical heat operator on the native velocity space. -/
noncomputable def wholeSpaceThreeRealHeatCLM (t : ℝ) (ht : 0 ≤ t) :
    SpatialL2 →L[ℝ] SpatialL2 :=
  realPartL2CLM.comp (((wholeSpaceThreeHeatCLM t ht).restrictScalars ℝ).comp
    complexifyL2LI.toContinuousLinearMap)

theorem wholeSpaceThree_complexify_realHeatCLM
    (t : ℝ) (ht : 0 ≤ t) (v : SpatialL2) :
    complexifyL2 (wholeSpaceThreeRealHeatCLM t ht v) =
      wholeSpaceThreeHeatCLM t ht (complexifyL2 v) := by
  change complexifyL2 (realPartL2CLM (wholeSpaceThreeHeatCLM t ht (complexifyL2 v))) = _
  apply complexify_realPartL2_of_conjugate_eq
  apply (conjugate_eq_iff_hermitian_fourier_eq _).mpr
  rw [wholeSpaceThree_fourier_heatCLM]
  exact wholeSpaceThree_heat_frequency_hermitian t ht _ (hermitian_fourier_complexify v)

theorem wholeSpaceThree_fourier_realHeatCLM
    (t : ℝ) (ht : 0 ≤ t) (v : SpatialL2) :
    𝓕 (complexifyL2 (wholeSpaceThreeRealHeatCLM t ht v)) =
      wholeSpaceThreeHeatFrequency t ht (𝓕 (complexifyL2 v)) := by
  rw [wholeSpaceThree_complexify_realHeatCLM, wholeSpaceThree_fourier_heatCLM]

theorem wholeSpaceThree_realHeatCLM_norm_le (t : ℝ) (ht : 0 ≤ t) :
    ‖wholeSpaceThreeRealHeatCLM t ht‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul, ← complexifyL2_norm (wholeSpaceThreeRealHeatCLM t ht v),
    ← Lp.norm_fourier_eq, wholeSpaceThree_fourier_realHeatCLM]
  exact (wholeSpaceThree_heat_frequency_norm_le t ht _).trans_eq
    (by rw [Lp.norm_fourier_eq, complexifyL2_norm])

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_realHeatCLM_norm_le

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA
open QFA.Endpoints.Agmon (ComplexVector)
open QFA.Endpoints.Representation QFA.LC001SpectralReduction

theorem wholeSpaceThree_exists_heatH1_velocity
    (t : ℝ) (ht : 0 < t) (v : SpatialL2) :
    ∃ u : PhysicalH1, physicalH1Velocity u = wholeSpaceThreeRealHeatCLM t ht.le v := by
  obtain ⟨u, hu, _⟩ := wholeSpaceThree_exists_nativeH1_heat t ht v
  refine ⟨u, complexifyL2LI.injective ((Lp.fourierTransformₗᵢ Space ComplexVector).injective ?_)⟩
  exact hu.trans (wholeSpaceThree_fourier_realHeatCLM t ht.le v).symm

/-- Positive-time heat smoothing as a bounded linear map into physical H¹. -/
noncomputable def wholeSpaceThreeHeatH1CLM (t : ℝ) (ht : 0 < t) :
    SpatialL2 →L[ℝ] PhysicalH1 := by
  let h := wholeSpaceThree_exists_heatH1_velocity t ht
  let U (v : SpatialL2) := (h v).choose
  have hU (v : SpatialL2) : physicalH1Velocity (U v) = wholeSpaceThreeRealHeatCLM t ht.le v :=
    (h v).choose_spec
  let L : SpatialL2 →ₗ[ℝ] PhysicalH1 :=
    { toFun := U
      map_add' := fun v w => by
        apply physicalH1Velocity_injective
        change physicalH1Velocity (U (v + w)) = physicalH1Velocity (U v + U w)
        rw [map_add, hU, hU, hU, map_add]
      map_smul' := fun a v => by
        apply physicalH1Velocity_injective
        change physicalH1Velocity (U (a • v)) = physicalH1Velocity (a • U v)
        rw [map_smul, hU, hU, map_smul] }
  let C := 1 + (4 * Real.pi ^ 2) * (2 * t)⁻¹
  refine L.mkContinuous (Real.sqrt C) fun v => ?_
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hb := wholeSpaceThree_nativeH1_heat_norm_sq_le t ht v (U v) (by
    rw [hU, wholeSpaceThree_fourier_realHeatCLM])
  change ‖U v‖ ≤ Real.sqrt C * ‖v‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hC]
  exact hb

@[simp] theorem wholeSpaceThree_heatH1CLM_velocity
    (t : ℝ) (ht : 0 < t) (v : SpatialL2) :
    physicalH1Velocity (wholeSpaceThreeHeatH1CLM t ht v) = wholeSpaceThreeRealHeatCLM t ht.le v :=
  (wholeSpaceThree_exists_heatH1_velocity t ht v).choose_spec

theorem wholeSpaceThree_heatH1CLM_norm_le (t : ℝ) (ht : 0 < t) :
    ‖wholeSpaceThreeHeatH1CLM t ht‖ ≤ Real.sqrt (1 + (4 * Real.pi ^ 2) * (2 * t)⁻¹) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  have hb := wholeSpaceThree_nativeH1_heat_norm_sq_le t ht v
    (wholeSpaceThreeHeatH1CLM t ht v) (by
      rw [wholeSpaceThree_heatH1CLM_velocity, wholeSpaceThree_fourier_realHeatCLM])
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact hb

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_heatH1CLM_norm_le

namespace Mejor.Fourierman

open intervalIntegral

/-- An integrable upper bound for the positive-time heat smoothing norm. -/
noncomputable def wholeSpaceThreeHeatKernelBound (t : ℝ) : ℝ :=
  1 + (Real.sqrt 2 * Real.pi) * t ^ (-(1 / 2 : ℝ))

theorem wholeSpaceThree_heatH1CLM_norm_le_kernel (t : ℝ) (ht : 0 < t) :
    ‖wholeSpaceThreeHeatH1CLM t ht‖ ≤ wholeSpaceThreeHeatKernelBound t := by
  refine (wholeSpaceThree_heatH1CLM_norm_le t ht).trans ?_
  have h : Real.sqrt (1 + 4 * Real.pi ^ 2 * (2 * t)⁻¹) ≤
      Real.sqrt 1 + Real.sqrt (4 * Real.pi ^ 2 * (2 * t)⁻¹) :=
    by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
      rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1),
        Real.sq_sqrt (by positivity)]
      have hn : 0 ≤ 2 * Real.sqrt 1 * Real.sqrt (4 * Real.pi ^ 2 * (2 * t)⁻¹) := by positivity
      linarith
  have he : Real.sqrt (4 * Real.pi ^ 2 * (2 * t)⁻¹) =
      (Real.sqrt 2 * Real.pi) * t ^ (-(1 / 2 : ℝ)) := by
    rw [show 4 * Real.pi ^ 2 * (2 * t)⁻¹ = 2 * Real.pi ^ 2 * t⁻¹ by
      field_simp; ring]
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi ^ 2),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq Real.pi_pos.le,
      Real.sqrt_inv, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
  simpa only [wholeSpaceThreeHeatKernelBound, Real.sqrt_one, he] using h

theorem wholeSpaceThree_heat_kernel_intervalIntegrable (T : ℝ) :
    IntervalIntegrable wholeSpaceThreeHeatKernelBound volume 0 T := by
  have hr : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) volume 0 T :=
    intervalIntegrable_rpow' (by norm_num)
  exact intervalIntegrable_const.add (hr.const_mul (Real.sqrt 2 * Real.pi))

theorem wholeSpaceThree_heat_kernel_integral (T : ℝ) (hT : 0 ≤ T) :
    (∫ t in Set.Ioo 0 T, wholeSpaceThreeHeatKernelBound t) =
      T + 2 * (Real.sqrt 2 * Real.pi) * Real.sqrt T := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT]
  unfold wholeSpaceThreeHeatKernelBound
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((intervalIntegrable_rpow' (by norm_num : -1 < -(1 / 2 : ℝ))).const_mul (Real.sqrt 2 * Real.pi)),
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num : -1 < -(1 / 2 : ℝ)))]
  norm_num
  rw [← Real.sqrt_eq_rpow]
  ring

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_heatH1CLM_norm_le_kernel
#print axioms Mejor.Fourierman.wholeSpaceThree_heat_kernel_integral

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA

/-- Duhamel integrand in the heat-lag variable, valued in native H¹. -/
noncomputable def wholeSpaceThreeHeatDuhamelIntegrand
    (F : ℝ → SpatialL2) (T r : ℝ) : PhysicalH1 :=
  if hr : 0 < r then wholeSpaceThreeHeatH1CLM r hr (F (T - r)) else 0

/-- Bounded measurable forcing gives an integrable native H¹ Duhamel term
with the explicit mass of the smoothing kernel. -/
theorem wholeSpaceThree_heat_duhamel_bound
    (F : ℝ → SpatialL2) (T M : ℝ) (hT : 0 ≤ T)
    (hF : ∀ s ∈ Set.Ioo 0 T, ‖F s‖ ≤ M)
    (hm : AEStronglyMeasurable (wholeSpaceThreeHeatDuhamelIntegrand F T)
      (volume.restrict (Set.Ioo 0 T))) :
    IntegrableOn (wholeSpaceThreeHeatDuhamelIntegrand F T) (Set.Ioo 0 T) volume ∧
      ‖∫ r in Set.Ioo 0 T, wholeSpaceThreeHeatDuhamelIntegrand F T r‖ ≤
        (T + 2 * (Real.sqrt 2 * Real.pi) * Real.sqrt T) * M := by
  let μ := (volume : Measure ℝ).restrict (Set.Ioo 0 T)
  have hk : Integrable wholeSpaceThreeHeatKernelBound μ :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
      (wholeSpaceThree_heat_kernel_intervalIntegrable T)).mono_set Set.Ioo_subset_Ioc_self
  have hb : ∀ᵐ r ∂μ, ‖wholeSpaceThreeHeatDuhamelIntegrand F T r‖ ≤
      wholeSpaceThreeHeatKernelBound r * M := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := T))]
      with r hr
    rw [wholeSpaceThreeHeatDuhamelIntegrand, dif_pos hr.1]
    have hs : T - r ∈ Set.Ioo 0 T := ⟨sub_pos.mpr hr.2, sub_lt_self _ hr.1⟩
    calc
      _ ≤ ‖wholeSpaceThreeHeatH1CLM r hr.1‖ * ‖F (T - r)‖ :=
        (wholeSpaceThreeHeatH1CLM r hr.1).le_opNorm _
      _ ≤ wholeSpaceThreeHeatKernelBound r * M :=
        mul_le_mul (wholeSpaceThree_heatH1CLM_norm_le_kernel r hr.1) (hF _ hs)
          (norm_nonneg _) ((norm_nonneg (wholeSpaceThreeHeatH1CLM r hr.1)).trans
            (wholeSpaceThree_heatH1CLM_norm_le_kernel r hr.1))
  have hkM : Integrable (fun r => wholeSpaceThreeHeatKernelBound r * M) μ := hk.mul_const M
  refine ⟨hkM.mono' hm hb, (norm_integral_le_of_norm_le hkM hb).trans_eq ?_⟩
  rw [integral_mul_const]
  exact congrArg (· * M) (wholeSpaceThree_heat_kernel_integral T hT)

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_heat_duhamel_bound

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA

theorem wholeSpaceThree_realHeat_solenoidal
    (r : ℝ) (hr : 0 < r) (v : SpatialL2) (hv : Solenoidal v) :
    Solenoidal (wholeSpaceThreeRealHeatCLM r hr.le v) := by
  obtain ⟨u, hu, hsol⟩ := wholeSpaceThree_exists_nativeH1_heat r hr v
  have he := wholeSpaceThree_heatH1CLM_velocity r hr v
  have hU : u = wholeSpaceThreeHeatH1CLM r hr v := by
    apply physicalH1Velocity_injective
    rw [he]
    exact (QFA.Endpoints.Representation.complexifyL2LI.injective
      ((Lp.fourierTransformₗᵢ Space QFA.Endpoints.Agmon.ComplexVector).injective
        (hu.trans (wholeSpaceThree_fourier_realHeatCLM r hr.le v).symm)))
  rw [← he, ← hU]
  exact hsol hv

/-- The native H¹ Duhamel integral has exactly the real L² Duhamel
velocity and is solenoidal whenever the forcing is solenoidal. -/
theorem wholeSpaceThree_heat_duhamel_velocity_solenoidal
    (F : ℝ → SpatialL2) (T : ℝ)
    (hi : IntegrableOn (wholeSpaceThreeHeatDuhamelIntegrand F T) (Set.Ioo 0 T) volume) :
    let V := physicalH1Velocity (∫ r in Set.Ioo 0 T, wholeSpaceThreeHeatDuhamelIntegrand F T r)
    V = (∫ r in Set.Ioo 0 T, if hr : 0 < r then wholeSpaceThreeRealHeatCLM r hr.le (F (T - r)) else 0) ∧
      ((∀ s ∈ Set.Ioo 0 T, Solenoidal (F s)) → Solenoidal V) := by
  let V := physicalH1Velocity (∫ r in Set.Ioo 0 T, wholeSpaceThreeHeatDuhamelIntegrand F T r)
  have he : V = ∫ r in Set.Ioo 0 T,
      physicalH1Velocity (wholeSpaceThreeHeatDuhamelIntegrand F T r) :=
    (physicalH1Velocity.integral_comp_comm hi).symm
  refine ⟨he.trans ?_, ?_⟩
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := T))]
      with r hr
    rw [wholeSpaceThreeHeatDuhamelIntegrand, dif_pos hr.1, dif_pos hr.1,
      wholeSpaceThree_heatH1CLM_velocity]
  · intro hF
    apply (solenoidal_iff_testCLM V).mpr
    intro φ
    rw [he, ← (solenoidalTestCLM φ).integral_comp_comm (physicalH1Velocity.integrable_comp hi)]
    calc
      _ = ∫ _r in Set.Ioo 0 T, (0 : ℝ) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := T))]
          with r hr
        rw [wholeSpaceThreeHeatDuhamelIntegrand, dif_pos hr.1, wholeSpaceThree_heatH1CLM_velocity]
        exact (solenoidal_iff_testCLM _).mp
          (wholeSpaceThree_realHeat_solenoidal r hr.1 _ (hF _ ⟨sub_pos.mpr hr.2, sub_lt_self _ hr.1⟩)) φ
      _ = 0 := integral_zero _ _

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_heat_duhamel_velocity_solenoidal

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA
open QFA.Endpoints.Agmon (ComplexL2)

theorem wholeSpaceThree_heat_symbol_lipschitz
    {a s t : ℝ} (ha : 0 < a) (hs : a ≤ s) (ht : a ≤ t) (r : ℝ) :
    |Real.exp (-(s * r ^ 2)) - Real.exp (-(t * r ^ 2))| ≤ |s - t| * a⁻¹ := by
  have ordered (s t : ℝ) (hs : a ≤ s) (hst : s ≤ t) :
      |Real.exp (-(s * r ^ 2)) - Real.exp (-(t * r ^ 2))| ≤ (t - s) * a⁻¹ := by
    have hexp : Real.exp (-(t * r ^ 2)) ≤ Real.exp (-(s * r ^ 2)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hst (sq_nonneg _)))
    rw [abs_of_nonneg (sub_nonneg.mpr hexp)]
    have he : Real.exp (-(t * r ^ 2)) =
        Real.exp (-(s * r ^ 2)) * Real.exp (-((t - s) * r ^ 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he, ← mul_one_sub]
    calc
      _ ≤ Real.exp (-(s * r ^ 2)) * ((t - s) * r ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-((t - s) * r ^ 2))])
          (Real.exp_pos _).le
      _ = (t - s) * (r ^ 2 * Real.exp (-(s * r ^ 2))) := by ring
      _ ≤ (t - s) * a⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hst)
        exact (wholeSpaceThree_heat_weight_le s r (ha.trans_le hs)).trans
          (inv_anti₀ ha hs)
  rcases le_total s t with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    exact ordered s t hs h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm]
    exact ordered t s ht h

theorem wholeSpaceThree_heat_frequency_lipschitz
    {a s t : ℝ} (ha : 0 < a) (hs : a ≤ s) (ht : a ≤ t) (f : ComplexL2) :
    ‖wholeSpaceThreeHeatFrequency s (ha.le.trans hs) f -
      wholeSpaceThreeHeatFrequency t (ha.le.trans ht) f‖ ≤ |s - t| * a⁻¹ * ‖f‖ := by
  let S := wholeSpaceThreeHeatFrequency s (ha.le.trans hs) f
  let T := wholeSpaceThreeHeatFrequency t (ha.le.trans ht) f
  let c : ℝ := |s - t| * a⁻¹
  have hc : 0 ≤ c := mul_nonneg (abs_nonneg _) (inv_nonneg.mpr ha.le)
  have he : ‖S - T‖ ≤ ‖c • f‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub S T, Lp.coeFn_smul c f,
      wholeSpaceThree_heat_frequency_ae s (ha.le.trans hs) f,
      wholeSpaceThree_heat_frequency_ae t (ha.le.trans ht) f] with ξ h₁ h₂ h₃ h₄
    rw [h₁, h₂, Pi.sub_apply, Pi.smul_apply, h₃, h₄, ← sub_smul,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs c, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_right (wholeSpaceThree_heat_symbol_lipschitz ha hs ht ‖ξ‖)
      (norm_nonneg _)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc] at he
  exact he

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_heat_frequency_lipschitz

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA
open QFA.Endpoints.Agmon (ComplexVector)
open QFA.Endpoints.Representation QFA.LC001SpectralReduction

theorem wholeSpaceThree_realHeat_lipschitz
    {a s t : ℝ} (ha : 0 < a) (hs : a ≤ s) (ht : a ≤ t) (v : SpatialL2) :
    ‖wholeSpaceThreeRealHeatCLM s (ha.le.trans hs) v -
      wholeSpaceThreeRealHeatCLM t (ha.le.trans ht) v‖ ≤ |s - t| * a⁻¹ * ‖v‖ := by
  let S := wholeSpaceThreeRealHeatCLM s (ha.le.trans hs) v
  let T := wholeSpaceThreeRealHeatCLM t (ha.le.trans ht) v
  change ‖S - T‖ ≤ _
  rw [← complexifyL2_norm (S - T)]
  change ‖complexifyL2LI (S - T)‖ ≤ _
  rw [map_sub]
  let F := Lp.fourierTransformₗᵢ Space ComplexVector
  rw [← F.norm_map (complexifyL2LI S - complexifyL2LI T), map_sub]
  change ‖𝓕 (complexifyL2 S) - 𝓕 (complexifyL2 T)‖ ≤ _
  dsimp [S, T]
  rw [wholeSpaceThree_fourier_realHeatCLM, wholeSpaceThree_fourier_realHeatCLM]
  simpa only [Lp.norm_fourier_eq, complexifyL2_norm] using
    wholeSpaceThree_heat_frequency_lipschitz ha hs ht (𝓕 (complexifyL2 v))

theorem wholeSpaceThree_heatH1_add
    (a t : ℝ) (ha : 0 < a) (ht : 0 ≤ t) (v : SpatialL2) :
    wholeSpaceThreeHeatH1CLM (a + t) (add_pos_of_pos_of_nonneg ha ht) v =
      wholeSpaceThreeHeatH1CLM a ha (wholeSpaceThreeRealHeatCLM t ht v) := by
  apply physicalH1Velocity_injective
  simp only [wholeSpaceThree_heatH1CLM_velocity]
  apply complexifyL2LI.injective
  apply (Lp.fourierTransformₗᵢ Space ComplexVector).injective
  change 𝓕 (complexifyL2 (wholeSpaceThreeRealHeatCLM (a + t) _ v)) =
    𝓕 (complexifyL2 (wholeSpaceThreeRealHeatCLM a ha.le (wholeSpaceThreeRealHeatCLM t ht v)))
  rw [wholeSpaceThree_fourier_realHeatCLM, wholeSpaceThree_fourier_realHeatCLM,
    wholeSpaceThree_fourier_realHeatCLM]
  exact wholeSpaceThree_heat_frequency_add a t ha.le ht _

theorem wholeSpaceThree_heatH1_time_lipschitz
    {a s t : ℝ} (ha : 0 < a) (hs : 2 * a ≤ s) (ht : 2 * a ≤ t) (v : SpatialL2) :
    ‖wholeSpaceThreeHeatH1CLM s (by linarith) v -
      wholeSpaceThreeHeatH1CLM t (by linarith) v‖ ≤
      ‖wholeSpaceThreeHeatH1CLM a ha‖ * (|s - t| * a⁻¹ * ‖v‖) := by
  have hs' : a ≤ s - a := by linarith
  have ht' : a ≤ t - a := by linarith
  have split (r : ℝ) (hr : 2 * a ≤ r) :
      wholeSpaceThreeHeatH1CLM r (by linarith) v =
        wholeSpaceThreeHeatH1CLM a ha (wholeSpaceThreeRealHeatCLM (r - a) (by linarith) v) := by
    simpa only [add_sub_cancel] using wholeSpaceThree_heatH1_add a (r - a) ha (by linarith) v
  rw [split s hs, split t ht, ← map_sub]
  refine ((wholeSpaceThreeHeatH1CLM a ha).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg (wholeSpaceThreeHeatH1CLM a ha)))
  rw [← show (s - a) - (t - a) = s - t by ring]
  exact wholeSpaceThree_realHeat_lipschitz ha hs' ht' v

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_heatH1_time_lipschitz

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA

theorem wholeSpaceThree_heat_duhamel_continuousOn
    (F : ℝ → SpatialL2) (T : ℝ) (hF : ContinuousOn F (Set.Ioo 0 T)) :
    ContinuousOn (wholeSpaceThreeHeatDuhamelIntegrand F T) (Set.Ioo 0 T) := by
  let G (r : ℝ) := F (T - r)
  have hg : ContinuousOn G (Set.Ioo 0 T) :=
    hF.comp (continuous_const.sub continuous_id).continuousOn
      (fun r hr => ⟨sub_pos.mpr hr.2, sub_lt_self _ hr.1⟩)
  rw [Metric.continuousOn_iff] at hg ⊢
  intro t ht ε hε
  let a := t / 4
  have ha : 0 < a := by dsimp [a]; linarith [ht.1]
  have hta : 2 * a ≤ t := by dsimp [a]; linarith [ht.1]
  let K := ‖wholeSpaceThreeHeatH1CLM a ha‖ * a⁻¹ * ‖G t‖
  let B := Real.sqrt (1 + (4 * Real.pi ^ 2) * (2 * a)⁻¹)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  obtain ⟨δ, hδ, hG⟩ := hg t ht (ε / (2 * (B + 1))) (by positivity)
  refine ⟨min δ (min (t / 2) (ε / (2 * (K + 1)))),
    lt_min hδ (lt_min (by linarith [ht.1]) (by positivity)), ?_⟩
  intro s hs hdist
  have habs : |s - t| = dist s t := (Real.dist_eq _ _).symm
  have hnear : |s - t| < t / 2 := by
    rw [habs]
    exact hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hsa : 2 * a ≤ s := by
    have hh := (abs_lt.mp hnear).1
    dsimp [a]
    linarith
  let S := wholeSpaceThreeHeatH1CLM s hs.1
  let U := wholeSpaceThreeHeatH1CLM t ht.1
  have hS : ‖S‖ ≤ B := by
    refine (wholeSpaceThree_heatH1CLM_norm_le s hs.1).trans (Real.sqrt_le_sqrt ?_)
    apply add_le_add_right
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by linarith)) (by positivity)
  have hdG := hG s hs (hdist.trans_le (min_le_left _ _))
  rw [dist_eq_norm] at hdG
  have hdK : |s - t| < ε / (2 * (K + 1)) := by
    rw [habs]
    exact hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hsmallG := (lt_div_iff₀ (show 0 < 2 * (B + 1) by positivity)).mp hdG
  have hsmallK := (lt_div_iff₀ (show 0 < 2 * (K + 1) by positivity)).mp hdK
  rw [dist_eq_norm, wholeSpaceThreeHeatDuhamelIntegrand, dif_pos hs.1,
    wholeSpaceThreeHeatDuhamelIntegrand, dif_pos ht.1]
  change ‖S (G s) - U (G t)‖ < ε
  have hsplit : S (G s) - U (G t) = S (G s - G t) + (S (G t) - U (G t)) := by
    rw [map_sub]
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans_lt ?_
  have hleft := (S.le_opNorm (G s - G t)).trans
    (mul_le_mul_of_nonneg_right hS (norm_nonneg _))
  have hright : ‖S (G t) - U (G t)‖ ≤ |s - t| * K := by
    refine (wholeSpaceThree_heatH1_time_lipschitz ha hsa hta (G t)).trans_eq ?_
    dsimp [K]
    ring
  exact (add_le_add hleft hright).trans_lt (by nlinarith [norm_nonneg (G s - G t), abs_nonneg (s - t)])

theorem wholeSpaceThree_heat_duhamel_aestronglyMeasurable
    (F : ℝ → SpatialL2) (T : ℝ) (hF : ContinuousOn F (Set.Ioo 0 T)) :
    AEStronglyMeasurable (wholeSpaceThreeHeatDuhamelIntegrand F T)
      (volume.restrict (Set.Ioo 0 T)) :=
  (wholeSpaceThree_heat_duhamel_continuousOn F T hF).aestronglyMeasurable_of_isSeparable
    measurableSet_Ioo (by
      change TopologicalSpace.IsSeparable {r : ℝ | r ∈ Set.Ioo 0 T}
      simpa only [Subtype.range_coe_subtype] using
        (TopologicalSpace.isSeparable_range (continuous_subtype_val (p := fun r : ℝ => r ∈ Set.Ioo 0 T))))

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_heat_duhamel_aestronglyMeasurable

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA
open MethbokeAddon.QuasiFeffermanA.H1Spectral
open QFA.Endpoints.Agmon (ComplexL2)
open QFA.Endpoints.Representation QFA.LC001SpectralReduction

/-- Smoothing an existing H¹ datum contracts the physical H¹ norm,
uniformly all the way down to time zero. -/
theorem wholeSpaceThree_heatH1_norm_le_initial
    (t : ℝ) (ht : 0 < t) (u : PhysicalH1) :
    ‖wholeSpaceThreeHeatH1CLM t ht (physicalH1Velocity u)‖ ≤ ‖u‖ := by
  let w := wholeSpaceThreeHeatH1CLM t ht (physicalH1Velocity u)
  let f : ComplexL2 := 𝓕 (complexifyL2 (physicalH1Velocity u))
  have hw : 𝓕 (complexifyL2 (physicalH1Velocity w)) = wholeSpaceThreeHeatFrequency t ht.le f := by
    change 𝓕 (complexifyL2 (physicalH1Velocity (wholeSpaceThreeHeatH1CLM t ht
      (physicalH1Velocity u)))) = _
    rw [wholeSpaceThree_heatH1CLM_velocity, wholeSpaceThree_fourier_realHeatCLM]
  have henergy : physicalH1Energy w ≤ physicalH1Energy u := by
    change ‖physicalH1Velocity w‖ ^ 2 ≤ ‖physicalH1Velocity u‖ ^ 2
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    change ‖physicalH1Velocity (wholeSpaceThreeHeatH1CLM t ht (physicalH1Velocity u))‖ ≤ _
    rw [wholeSpaceThree_heatH1CLM_velocity]
    exact ((wholeSpaceThreeRealHeatCLM t ht.le).le_opNorm _).trans
      (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (wholeSpaceThree_realHeatCLM_norm_le t ht.le) (norm_nonneg (physicalH1Velocity u)))
  have hY : physicalH1Enstrophy w ≤ physicalH1Enstrophy u := by
    rw [physicalH1_enstrophy_eq_fourier, physicalH1_enstrophy_eq_fourier]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply integral_mono_ae (physicalH1_fourier_enstrophy_integrable w)
      (physicalH1_fourier_enstrophy_integrable u)
    filter_upwards [wholeSpaceThree_heat_frequency_ae t ht.le f] with ξ hξ
    rw [hw, hξ]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht.le (sq_nonneg _))))
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖w‖ ^ 2 ≤ ‖u‖ ^ 2
  rw [physicalH1_norm_sq_eq_energy_add_enstrophy, physicalH1_norm_sq_eq_energy_add_enstrophy]
  exact add_le_add henergy hY

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_heatH1_norm_le_initial

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA
open MethbokeAddon.QuasiFeffermanA.H1Spectral
open QFA.Endpoints.Agmon (ComplexL2 ComplexVector)
open QFA.Endpoints.Representation QFA.LC001SpectralReduction

set_option maxHeartbeats 800000 in
/-- The physical H¹ heat path attains its initial datum strongly from the right. -/
theorem wholeSpaceThree_heatH1_tendsto_initial (u : PhysicalH1) :
    Filter.Tendsto
      (fun t : ℝ => if ht : 0 < t then wholeSpaceThreeHeatH1CLM t ht (physicalH1Velocity u) else u)
      (𝓝[>] 0) (𝓝 u) := by
  let U (t : ℝ) := if ht : 0 < t then wholeSpaceThreeHeatH1CLM t ht (physicalH1Velocity u) else u
  let f : ComplexL2 := 𝓕 (complexifyL2 (physicalH1Velocity u))
  let A (ξ : Space) := ‖f ξ‖ ^ 2 + (4 * Real.pi ^ 2) * (‖ξ‖ ^ 2 * ‖f ξ‖ ^ 2)
  let m (t : ℝ) (ξ : Space) := Real.exp (-(t * ‖ξ‖ ^ 2)) - 1
  have hA : Integrable A volume := (integrable_fourier_energy (physicalH1Velocity u)).add
    ((physicalH1_fourier_enstrophy_integrable u).const_mul (4 * Real.pi ^ 2))
  have hAn (ξ : Space) : 0 ≤ A ξ := by dsimp [A]; positivity
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hconv : Filter.Tendsto (fun t : ℝ => ∫ ξ, m t ξ ^ 2 * A ξ) (𝓝[>] 0) (𝓝 0) := by
    have hm (t : ℝ) : Continuous (m t) := by
      exact (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)).neg).sub
        continuous_const
    have hc := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure Space))
      (f := fun _ => (0 : ℝ)) A
      (Filter.Eventually.of_forall fun t => ((hm t).pow 2).aestronglyMeasurable.mul hA.aestronglyMeasurable)
      (hp.mono fun t ht => Filter.Eventually.of_forall fun ξ => by
        have hle : Real.exp (-(t * ‖ξ‖ ^ 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht.le (sq_nonneg _)))
        have hlow : -(1 : ℝ) ≤ m t ξ := by dsimp [m]; linarith [Real.exp_pos (-(t * ‖ξ‖ ^ 2))]
        have hhigh : m t ξ ≤ 1 := by dsimp [m]; linarith
        have hs : m t ξ ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hhigh) (by linarith : 0 ≤ 1 + m t ξ)]
        change ‖m t ξ ^ 2 * A ξ‖ ≤ A ξ
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hAn ξ))]
        exact mul_le_of_le_one_left (hAn ξ) hs)
      hA (Filter.Eventually.of_forall fun ξ => by
        have hc : Continuous (fun t => m t ξ ^ 2 * A ξ) := by dsimp [m]; fun_prop
        simpa [m] using hc.continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
    simpa using hc
  have hn : (fun t : ℝ => ‖U t - u‖ ^ 2) =ᶠ[𝓝[>] 0] fun t => ∫ ξ, m t ξ ^ 2 * A ξ := by
    filter_upwards [hp] with t ht
    let V := Lp.fourierTransformₗᵢ Space ComplexVector
    have he : (𝓕 (complexifyL2 (physicalH1Velocity (U t - u))) : ComplexL2) =
        wholeSpaceThreeHeatFrequency t ht.le f - f := by
      change V (complexifyL2LI (physicalH1Velocity (U t - u))) = _
      rw [map_sub, map_sub, map_sub]
      change (𝓕 (complexifyL2 (physicalH1Velocity (U t))) : ComplexL2) - f = _
      rw [show U t = wholeSpaceThreeHeatH1CLM t ht (physicalH1Velocity u) from dif_pos ht,
        wholeSpaceThree_heatH1CLM_velocity, wholeSpaceThree_fourier_realHeatCLM]
    have hrep : ∀ᵐ ξ ∂volume,
        ‖(𝓕 (complexifyL2 (physicalH1Velocity (U t - u))) : ComplexL2) ξ‖ ^ 2 =
          m t ξ ^ 2 * ‖f ξ‖ ^ 2 := by
      rw [he]
      filter_upwards [Lp.coeFn_sub (wholeSpaceThreeHeatFrequency t ht.le f) f,
        wholeSpaceThree_heat_frequency_ae t ht.le f] with ξ h₁ h₂
      rw [h₁, Pi.sub_apply, h₂]
      have hm : m t ξ • f ξ = Real.exp (-(t * ‖ξ‖ ^ 2)) • f ξ - f ξ := by
        simp [m, sub_smul]
      rw [← hm, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [physicalH1_norm_sq_eq_fourier,
      ← integral_const_mul, ← integral_add
        (integrable_fourier_energy (physicalH1Velocity (U t - u)))
        ((physicalH1_fourier_enstrophy_integrable (U t - u)).const_mul (4 * Real.pi ^ 2))]
    apply integral_congr_ae
    filter_upwards [hrep] with ξ hx
    dsimp only [A]
    rw [hx]
    ring
  have hs := hconv.congr' hn.symm
  have hs' := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _), dist_eq_norm] using hs'

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_heatH1_tendsto_initial

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA

/-- The nonlinearity maps L² derivative and L⁶ velocity into L³ᐟ²,
the forcing space dictated by the H¹ scalings in three dimensions. -/
theorem wholeSpaceThree_convection_LthreeHalves
    (D : Space → Space →L[ℝ] Space) (v : Space → Space)
    (hD : MemLp D 2 volume) (hv : MemLp v 6 volume) :
    MemLp (fun x => D x (v x)) (3 / 2) volume ∧
      eLpNorm (fun x => D x (v x)) (3 / 2) volume ≤
        eLpNorm D 2 volume * eLpNorm v 6 volume := by
  have hp : ENNReal.HolderTriple (2 : ℝ≥0∞) 6 (3 / 2) := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (by simp [ENNReal.add_eq_top, ENNReal.inv_eq_top])
      (by simp [ENNReal.inv_eq_top])).mp
    rw [ENNReal.toReal_add (by simp [ENNReal.inv_eq_top]) (by simp [ENNReal.inv_eq_top])]
    norm_num [ENNReal.toReal_div]⟩
  have hb := eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm
    (μ := volume) (p := 2) (q := 6) (r := 3 / 2) (hpqr := hp)
    hD.aestronglyMeasurable hv.aestronglyMeasurable
    (fun (A : Space →L[ℝ] Space) (y : Space) => A y) 1
    (Filter.Eventually.of_forall fun x => by
      simpa only [NNReal.coe_one, one_mul] using (D x).le_opNorm (v x))
  simp only [ENNReal.coe_one, one_mul] at hb
  have hc : Continuous (fun z : (Space →L[ℝ] Space) × Space => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  exact ⟨⟨hc.comp_aestronglyMeasurable (hD.aestronglyMeasurable.prodMk hv.aestronglyMeasurable),
    hb.trans_lt (ENNReal.mul_lt_top hD.eLpNorm_lt_top hv.eLpNorm_lt_top)⟩, hb⟩

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_convection_LthreeHalves

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA GaussianFourier

theorem wholeSpaceThree_gaussian_integrable (b : ℝ) (hb : 0 < b) :
    Integrable (fun x : Space => Real.exp (-b * ‖x‖ ^ 2)) volume := by
  have hc := integrable_cexp_neg_mul_sq_norm_add (V := Space) (b := (b : ℂ))
    (show 0 < (b : ℂ).re from hb) 0 (0 : Space)
  have he : Continuous (fun x : Space => Real.exp (-b * ‖x‖ ^ 2)) := by fun_prop
  refine hc.mono he.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Complex.norm_exp]
  simp [← Complex.ofReal_pow]

/-- The sixth power of the spatial Gaussian has the exact three-dimensional
mass needed for the L³ᐟ² to L² heat estimate. -/
theorem wholeSpaceThree_gaussian_sixth_power (b : ℝ) (hb : 0 < b) :
    Integrable (fun x : Space => Real.exp (-b * ‖x‖ ^ 2) ^ (6 : ℕ)) volume ∧
      (∫ x : Space, Real.exp (-b * ‖x‖ ^ 2) ^ (6 : ℕ)) =
        (Real.pi / (6 * b)) ^ (3 / 2 : ℝ) := by
  have he (x : Space) : Real.exp (-b * ‖x‖ ^ 2) ^ (6 : ℕ) =
      Real.exp (-(6 * b) * ‖x‖ ^ 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [he]
  refine ⟨wholeSpaceThree_gaussian_integrable (6 * b) (by positivity), ?_⟩
  simpa [Space, finrank_euclideanSpace] using
    (integral_rexp_neg_mul_sq_norm (V := Space) (b := 6 * b) (by positivity))

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_gaussian_sixth_power

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA

/-- The spatial Gaussian with Fourier symbol exp(-t |ξ|²). -/
noncomputable def wholeSpaceThreeGaussian (t : ℝ) (x : Space) : ℝ :=
  (Real.pi / t) ^ (3 / 2 : ℝ) * Real.exp (-(Real.pi ^ 2 / t) * ‖x‖ ^ 2)

theorem wholeSpaceThree_gaussian_eLpNorm_sixFifths (b : ℝ) (hb : 0 < b) :
    eLpNorm (fun x : Space => Real.exp (-b * ‖x‖ ^ 2)) (6 / 5) volume =
      ENNReal.ofReal ((Real.pi / ((6 / 5) * b)) ^ (5 / 4 : ℝ)) := by
  let c : ℝ := (6 / 5) * b
  have hc : 0 < c := by dsimp [c]; positivity
  have he (x : Space) : ‖Real.exp (-b * ‖x‖ ^ 2)‖ₑ ^ (6 / 5 : ℝ) =
      ENNReal.ofReal (Real.exp (-c * ‖x‖ ^ 2)) := by
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.exp_pos _).le,
      ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    congr 2
    dsimp [c]
    ring
  have hI : (∫ x : Space, Real.exp (-c * ‖x‖ ^ 2)) =
      (Real.pi / c) ^ (3 / 2 : ℝ) := by
    simpa [Space, finrank_euclideanSpace] using
      (GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Space) hc)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by finiteness)]
  have hp : ((6 / 5 : ℝ≥0∞)).toReal = (6 / 5 : ℝ) := by norm_num [ENNReal.toReal_div]
  rw [hp]
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal (wholeSpaceThree_gaussian_integrable c hc)
    (Filter.Eventually.of_forall fun x => (Real.exp_pos (-c * ‖x‖ ^ 2)).le), hI,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_mul (by positivity)]
  norm_num [c]

theorem wholeSpaceThree_normalized_gaussian_eLpNorm_sixFifths (t : ℝ) (ht : 0 < t) :
    eLpNorm (wholeSpaceThreeGaussian t) (6 / 5) volume =
      ENNReal.ofReal ((Real.pi / t) ^ (3 / 2 : ℝ) *
        (t / ((6 / 5) * Real.pi)) ^ (5 / 4 : ℝ)) := by
  let c := (Real.pi / t) ^ (3 / 2 : ℝ)
  let b := Real.pi ^ 2 / t
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  change eLpNorm (c • fun x : Space => Real.exp (-b * ‖x‖ ^ 2)) (6 / 5) volume = _
  rw [eLpNorm_const_smul, wholeSpaceThree_gaussian_eLpNorm_sixFifths b hb, ← ofReal_norm,
    Real.norm_of_nonneg hc, ← ENNReal.ofReal_mul hc]
  have he : Real.pi / ((6 / 5) * b) = t / ((6 / 5) * Real.pi) := by
    dsimp [b]
    field_simp [Real.pi_ne_zero, ht.ne']
  rw [he]

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_normalized_gaussian_eLpNorm_sixFifths

namespace Mejor.Fourierman

/-- Two Hölder steps give the pointwise squared bound used in Young's
L⁶ᐟ⁵ * L³ᐟ² to L² inequality. The first factor can then be integrated
in the convolution output variable by Tonelli. -/
theorem wholeSpaceThree_young_convolution_pointwise
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (k f : α → ℝ≥0∞) (hk : AEMeasurable k μ) (hf : AEMeasurable f μ) :
    (∫⁻ y, k y * f y ∂μ) ^ 2 ≤
      (∫⁻ y, k y ^ (6 / 5 : ℝ) * f y ^ (3 / 2 : ℝ) ∂μ) *
        ((∫⁻ y, k y ^ (6 / 5 : ℝ) ∂μ) ^ (2 / 3 : ℝ) *
          (∫⁻ y, f y ^ (3 / 2 : ℝ) ∂μ) ^ (1 / 3 : ℝ)) := by
  let A (y : α) := k y ^ (3 / 5 : ℝ) * f y ^ (3 / 4 : ℝ)
  let B (y : α) := k y ^ (2 / 5 : ℝ) * f y ^ (1 / 4 : ℝ)
  have hc : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have hq : (3 / 2 : ℝ).HolderConjugate 3 := Real.holderConjugate_iff.mpr (by norm_num)
  have hA : AEMeasurable A μ := (hk.pow_const _).mul (hf.pow_const _)
  have hB : AEMeasurable B μ := (hk.pow_const _).mul (hf.pow_const _)
  have hAB : A * B = fun y => k y * f y := by
    funext y
    change (k y ^ (3 / 5 : ℝ) * f y ^ (3 / 4 : ℝ)) *
      (k y ^ (2 / 5 : ℝ) * f y ^ (1 / 4 : ℝ)) = _
    rw [mul_mul_mul_comm, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
      ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have ha (y : α) : A y ^ (2 : ℝ) = k y ^ (6 / 5 : ℝ) * f y ^ (3 / 2 : ℝ) := by
    dsimp [A]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    norm_num
  have hb (y : α) : B y ^ (2 : ℝ) = k y ^ (4 / 5 : ℝ) * f y ^ (1 / 2 : ℝ) := by
    dsimp [B]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    norm_num
  have hfirst := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc hA hB
  rw [hAB] at hfirst
  simp_rw [ha, hb] at hfirst
  have hsecond := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hq
    (hk.pow_const (4 / 5 : ℝ)) (hf.pow_const (1 / 2 : ℝ))
  simp only [Pi.mul_apply, ← ENNReal.rpow_mul] at hsecond
  have hsecond' :
      (∫⁻ y, k y ^ (4 / 5 : ℝ) * f y ^ (1 / 2 : ℝ) ∂μ) ≤
        (∫⁻ y, k y ^ (6 / 5 : ℝ) ∂μ) ^ (2 / 3 : ℝ) *
          (∫⁻ y, f y ^ (3 / 2 : ℝ) ∂μ) ^ (1 / 3 : ℝ) := by
    norm_num at hsecond ⊢
    exact hsecond
  have hsq := ENNReal.rpow_le_rpow hfirst (by norm_num : (0 : ℝ) ≤ 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hsq
  norm_num at hsq
  exact hsq.trans (mul_le_mul_of_nonneg_left hsecond' bot_le)

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_young_convolution_pointwise

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA

/-- Young's squared L² bound for the nonnegative scalar convolution.
This is the norm majorant for the vector-valued Gaussian convolution. -/
theorem wholeSpaceThree_young_convolution_lintegral
    (k f : Space → ℝ≥0∞) (hk : Measurable k) (hf : Measurable f)
    (hkfin : (∫⁻ y, k y ^ (6 / 5 : ℝ)) ≠ ∞)
    (hffin : (∫⁻ y, f y ^ (3 / 2 : ℝ)) ≠ ∞) :
    (∫⁻ x, (∫⁻ y, k (x - y) * f y) ^ 2) ≤
      (∫⁻ y, k y ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ) *
        (∫⁻ y, f y ^ (3 / 2 : ℝ)) ^ (4 / 3 : ℝ) := by
  let K := ∫⁻ y, k y ^ (6 / 5 : ℝ)
  let F := ∫⁻ y, f y ^ (3 / 2 : ℝ)
  let C := K ^ (2 / 3 : ℝ) * F ^ (1 / 3 : ℝ)
  let P (x y : Space) := k (x - y) ^ (6 / 5 : ℝ) * f y ^ (3 / 2 : ℝ)
  have hc : C ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hkfin).ne
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hffin).ne
  have hP : Measurable (Function.uncurry P) :=
    ((hk.comp (measurable_fst.sub measurable_snd)).pow_const _).mul
      ((hf.comp measurable_snd).pow_const _)
  have hm : (∫⁻ x, ∫⁻ y, P x y) = K * F := by
    rw [lintegral_lintegral_swap hP.aemeasurable]
    calc
      _ = ∫⁻ y, K * f y ^ (3 / 2 : ℝ) := by
        apply lintegral_congr
        intro y
        dsimp only [P, K]
        have hk' : AEMeasurable (fun x : Space => k (x - y) ^ (6 / 5 : ℝ)) volume :=
          ((hk.comp (measurable_id.sub measurable_const)).pow_const _).aemeasurable
        rw [lintegral_mul_const'' _ hk',
          lintegral_sub_right_eq_self (fun x => k x ^ (6 / 5 : ℝ))]
      _ = _ := lintegral_const_mul _ (hf.pow_const _)
  change _ ≤ K ^ (5 / 3 : ℝ) * F ^ (4 / 3 : ℝ)
  calc
    _ ≤ ∫⁻ x, (∫⁻ y, P x y) * C := by
      apply lintegral_mono
      intro x
      have h := wholeSpaceThree_young_convolution_pointwise volume (fun y => k (x - y)) f
        (hk.comp (measurable_const.sub measurable_id)).aemeasurable hf.aemeasurable
      rw [lintegral_sub_left_eq_self (fun y => k y ^ (6 / 5 : ℝ))] at h
      exact h
    _ = (K * F) * C := by rw [lintegral_mul_const' _ _ hc, hm]
    _ = _ := by
      dsimp only [C]
      rw [mul_mul_mul_comm]
      calc
        _ = (K ^ (1 : ℝ) * K ^ (2 / 3 : ℝ)) * (F ^ (1 : ℝ) * F ^ (1 / 3 : ℝ)) := by
          simp only [ENNReal.rpow_one]
        _ = _ := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
            ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
          norm_num

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_young_convolution_lintegral

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA

/-- Young's bound for the actual vector-valued Bochner convolution. -/
theorem wholeSpaceThree_young_vector_convolution
    (k : Space → ℝ) (f : Space → Space) (hk : Measurable k) (hf : Measurable f)
    (hkLp : MemLp k (6 / 5) volume) (hfLp : MemLp f (3 / 2) volume) :
    MemLp (fun x => ∫ y, k (x - y) • f y) 2 volume ∧
      eLpNorm (fun x => ∫ y, k (x - y) • f y) 2 volume ≤
        eLpNorm k (6 / 5) volume * eLpNorm f (3 / 2) volume := by
  let g (x : Space) := ∫ y, k (x - y) • f y
  have hk6 : ((6 / 5 : ℝ≥0∞)).toReal = (6 / 5 : ℝ) := by norm_num [ENNReal.toReal_div]
  have hf3 : ((3 / 2 : ℝ≥0∞)).toReal = (3 / 2 : ℝ) := by norm_num [ENNReal.toReal_div]
  have hkform := eLpNorm_eq_lintegral_rpow_enorm_toReal (f := k) (μ := volume)
    (p := 6 / 5) (by norm_num) (by finiteness)
  have hfform := eLpNorm_eq_lintegral_rpow_enorm_toReal (f := f) (μ := volume)
    (p := 3 / 2) (by norm_num) (by finiteness)
  rw [hk6] at hkform
  rw [hf3] at hfform
  have hkfin := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by norm_num : (6 / 5 : ℝ≥0∞) ≠ 0)
    (by finiteness) hkLp.eLpNorm_lt_top
  have hffin := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by norm_num : (3 / 2 : ℝ≥0∞) ≠ 0)
    (by finiteness) hfLp.eLpNorm_lt_top
  rw [hk6] at hkfin
  rw [hf3] at hffin
  have hY := wholeSpaceThree_young_convolution_lintegral
    (fun x => ‖k x‖ₑ) (fun x => ‖f x‖ₑ) hk.enorm hf.enorm hkfin.ne hffin.ne
  have hsq : eLpNorm g 2 volume ^ 2 ≤
      (eLpNorm k (6 / 5) volume * eLpNorm f (3 / 2) volume) ^ 2 := by
    rw [eLpNorm_two_sq_eq_lintegral_norm_sq, hkform, hfform, mul_pow]
    simp_rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
    refine le_trans ?_ hY
    apply lintegral_mono
    intro x
    have hn := enorm_integral_le_lintegral_enorm (μ := (volume : Measure Space))
      (fun y => k (x - y) • f y)
    simp only [enorm_smul] at hn
    simpa only [ENNReal.rpow_two] using ENNReal.rpow_le_rpow hn (by norm_num : (0 : ℝ) ≤ 2)
  have hbound : eLpNorm g 2 volume ≤ eLpNorm k (6 / 5) volume * eLpNorm f (3 / 2) volume := by
    rw [← ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)]
    simp only [ENNReal.rpow_two]
    exact hsq
  have hm : StronglyMeasurable (fun z : Space × Space => k (z.1 - z.2) • f z.2) :=
    ((hk.comp (measurable_fst.sub measurable_snd)).smul (hf.comp measurable_snd)).stronglyMeasurable
  exact ⟨⟨hm.integral_prod_right'.aestronglyMeasurable,
    hbound.trans_lt (ENNReal.mul_lt_top hkLp.eLpNorm_lt_top hfLp.eLpNorm_lt_top)⟩, hbound⟩

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_young_vector_convolution

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA

/-- The spatial Gaussian normalization agrees with the native heat symbol. -/
theorem wholeSpaceThree_fourier_gaussian (t : ℝ) (ht : 0 < t) (ξ : Space) :
    𝓕 (fun x : Space => (wholeSpaceThreeGaussian t x : ℂ)) ξ =
      (Real.exp (-(t * ‖ξ‖ ^ 2)) : ℂ) := by
  let b : ℝ := Real.pi ^ 2 / t
  let c : ℝ := (Real.pi / t) ^ (3 / 2 : ℝ)
  let g (x : Space) := Complex.exp (-(b : ℂ) * (‖x‖ : ℂ) ^ 2)
  have hb : 0 < b := by dsimp [b]; positivity
  have he : (fun x : Space => (wholeSpaceThreeGaussian t x : ℂ)) = (c : ℂ) • g := by
    funext x
    simp only [wholeSpaceThreeGaussian, Complex.ofReal_mul, Complex.ofReal_exp,
      Complex.ofReal_neg, Complex.ofReal_pow, Pi.smul_apply, smul_eq_mul, b, c, g]
  rw [he]
  have hlin : 𝓕 ((c : ℂ) • g) ξ = (c : ℂ) * 𝓕 g ξ := by
    exact congrFun (VectorFourier.fourierIntegral_const_smul _ volume _ g (c : ℂ)) ξ
  rw [hlin]
  have hG := fourier_gaussian_innerProductSpace (V := Space) (b := (b : ℂ))
    (show 0 < (b : ℂ).re from hb) ξ
  have hdim : Module.finrank ℝ Space = 3 := by simp [Space, finrank_euclideanSpace]
  rw [hdim] at hG
  change 𝓕 g ξ = _ at hG
  rw [hG]
  have hbase : Real.pi / b = t / Real.pi := by
    dsimp [b]
    field_simp [Real.pi_ne_zero, ht.ne']
  have hpow : ((Real.pi : ℂ) / (b : ℂ)) ^ (↑(3 : ℕ) / 2 : ℂ) =
      (((t / Real.pi) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, hbase, Complex.ofReal_cpow (by positivity)]
    norm_num
  rw [hpow]
  have hnorm : c * (t / Real.pi) ^ (3 / 2 : ℝ) = 1 := by
    dsimp [c]
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    have hh : Real.pi / t * (t / Real.pi) = 1 := by field_simp [Real.pi_ne_zero, ht.ne']
    rw [hh, Real.one_rpow]
  rw [← mul_assoc, ← Complex.ofReal_mul, hnorm, Complex.ofReal_one, one_mul, Complex.ofReal_exp]
  congr 1
  dsimp [b]
  push_cast
  field_simp [Real.pi_ne_zero, ht.ne']

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_fourier_gaussian

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA
open QFA.Endpoints.Agmon (ComplexVector)

/-- On integrable vector fields, the Gaussian Bochner convolution has the
native heat multiplier as its Fourier transform. -/
theorem wholeSpaceThree_fourier_gaussian_convolution
    (t : ℝ) (ht : 0 < t) (f : Space → ComplexVector) (hf : Integrable f volume)
    (ξ : Space) :
    𝓕 (fun x : Space => ∫ y, wholeSpaceThreeGaussian t (x - y) • f y) ξ =
      Real.exp (-(t * ‖ξ‖ ^ 2)) • (𝓕 f) ξ := by
  let k (x : Space) : ℂ := wholeSpaceThreeGaussian t x
  have hk : Integrable (wholeSpaceThreeGaussian t) volume := by
    unfold wholeSpaceThreeGaussian
    exact (wholeSpaceThree_gaussian_integrable (Real.pi ^ 2 / t) (by positivity)).const_mul _
  have hk' : Integrable k volume := Complex.ofRealCLM.integrable_comp hk
  have h := Real.fourier_smul_convolution_eq hk' hf ξ
  rw [wholeSpaceThree_fourier_gaussian t ht ξ] at h
  have hc : convolution k f (ContinuousLinearMap.lsmul ℂ ℂ) volume =
      fun x : Space => ∫ y, wholeSpaceThreeGaussian t (x - y) • f y := by
    funext x
    rw [convolution_eq_swap]
    rfl
  rw [hc] at h
  exact h

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_fourier_gaussian_convolution

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA

theorem wholeSpaceThree_gaussian_eLpNorm_parabolic (t : ℝ) (ht : 0 < t) :
    eLpNorm (wholeSpaceThreeGaussian t) (6 / 5) volume =
      ENNReal.ofReal
        ((Real.pi ^ (3 / 2 : ℝ) / ((6 / 5) * Real.pi) ^ (5 / 4 : ℝ)) *
          t ^ (-(1 / 4 : ℝ))) := by
  rw [wholeSpaceThree_normalized_gaussian_eLpNorm_sixFifths t ht]
  congr 1
  rw [Real.div_rpow Real.pi_pos.le ht.le, Real.div_rpow ht.le (by positivity)]
  have he : t ^ (5 / 4 : ℝ) / t ^ (3 / 2 : ℝ) = t ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_sub ht]
    norm_num
  rw [← he]
  ring

/-- Gaussian convolution takes genuine L³ᐟ² forcing to physical L²,
with precisely the parabolic t⁻¹ᐟ⁴ scale. -/
theorem wholeSpaceThree_gaussian_convolution_memLp
    (t : ℝ) (ht : 0 < t) (f : Space → Space) (hf : Measurable f)
    (hfLp : MemLp f (3 / 2) volume) :
    MemLp (fun x => ∫ y, wholeSpaceThreeGaussian t (x - y) • f y) 2 volume ∧
      eLpNorm (fun x => ∫ y, wholeSpaceThreeGaussian t (x - y) • f y) 2 volume ≤
        ENNReal.ofReal
          ((Real.pi ^ (3 / 2 : ℝ) / ((6 / 5) * Real.pi) ^ (5 / 4 : ℝ)) *
            t ^ (-(1 / 4 : ℝ))) * eLpNorm f (3 / 2) volume := by
  have hc : Continuous (wholeSpaceThreeGaussian t) := by
    unfold wholeSpaceThreeGaussian
    fun_prop
  have hk : MemLp (wholeSpaceThreeGaussian t) (6 / 5) volume :=
    ⟨hc.aestronglyMeasurable, by
      rw [wholeSpaceThree_gaussian_eLpNorm_parabolic t ht]
      exact ENNReal.ofReal_lt_top⟩
  simpa only [wholeSpaceThree_gaussian_eLpNorm_parabolic t ht] using
    wholeSpaceThree_young_vector_convolution (wholeSpaceThreeGaussian t) f hc.measurable hf hk hfLp

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_gaussian_convolution_memLp

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA
open MethbokeAddon.QuasiFeffermanA.LerayMultiplier
open MethbokeAddon.QuasiFeffermanA.LerayH1
open QFA.Endpoints.Agmon (ComplexVector)
open QFA.Endpoints.Representation QFA.LC001SpectralReduction

/-- Split the heat lag into two equal parts. Gaussian convolution handles
the L³ᐟ² forcing, then Leray projection and native heat give a solenoidal H¹ output. -/
theorem wholeSpaceThree_projected_rough_heat_bound
    (r : ℝ) (hr : 0 < r) (f : Space → Space) (hf : Measurable f)
    (hfLp : MemLp f (3 / 2) volume) :
    ∃ (g : SpatialL2) (u : PhysicalH1),
      (g : Space → Space) =ᵐ[volume] (fun x => ∫ y, wholeSpaceThreeGaussian r (x - y) • f y) ∧
      physicalH1Velocity u = wholeSpaceThreeRealHeatCLM r hr.le (realLeray g) ∧
      Solenoidal (physicalH1Velocity u) ∧
      ‖u‖ ≤
        (Real.pi ^ (3 / 2 : ℝ) / ((6 / 5) * Real.pi) ^ (5 / 4 : ℝ)) *
          (r ^ (-(1 / 4 : ℝ)) + (Real.sqrt 2 * Real.pi) * r ^ (-(3 / 4 : ℝ))) *
            (eLpNorm f (3 / 2) volume).toReal := by
  let G (x : Space) := ∫ y, wholeSpaceThreeGaussian r (x - y) • f y
  let C := Real.pi ^ (3 / 2 : ℝ) / ((6 / 5) * Real.pi) ^ (5 / 4 : ℝ)
  obtain ⟨hg, hb⟩ := wholeSpaceThree_gaussian_convolution_memLp r hr f hf hfLp
  let g : SpatialL2 := hg.toLp G
  let u := wholeSpaceThreeHeatH1CLM r hr (realLeray g)
  have hu : physicalH1Velocity u = wholeSpaceThreeRealHeatCLM r hr.le (realLeray g) :=
    wholeSpaceThree_heatH1CLM_velocity r hr _
  refine ⟨g, u, hg.coeFn_toLp, hu, ?_, ?_⟩
  · rw [hu]
    exact wholeSpaceThree_realHeat_solenoidal r hr _ (solenoidal_realLeray g)
  have hgNorm : ‖g‖ ≤ C * r ^ (-(1 / 4 : ℝ)) * (eLpNorm f (3 / 2) volume).toReal := by
    have hh := ENNReal.toReal_mono
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfLp.eLpNorm_lt_top).ne hb
    change (eLpNorm G 2 volume).toReal ≤
      (ENNReal.ofReal (C * r ^ (-(1 / 4 : ℝ))) * eLpNorm f (3 / 2) volume).toReal at hh
    rw [Lp.norm_def, eLpNorm_congr_ae hg.coeFn_toLp]
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (show 0 ≤ C * r ^ (-(1 / 4 : ℝ)) by dsimp [C]; positivity)] using hh
  have hk : 0 ≤ wholeSpaceThreeHeatKernelBound r := by
    unfold wholeSpaceThreeHeatKernelBound
    positivity
  calc
    ‖u‖ ≤ ‖wholeSpaceThreeHeatH1CLM r hr‖ * ‖realLeray g‖ :=
      (wholeSpaceThreeHeatH1CLM r hr).le_opNorm _
    _ ≤ wholeSpaceThreeHeatKernelBound r * ‖g‖ :=
      mul_le_mul (wholeSpaceThree_heatH1CLM_norm_le_kernel r hr) (norm_realLeray_le g)
        (norm_nonneg _) hk
    _ ≤ wholeSpaceThreeHeatKernelBound r *
        (C * r ^ (-(1 / 4 : ℝ)) * (eLpNorm f (3 / 2) volume).toReal) :=
      mul_le_mul_of_nonneg_left hgNorm hk
    _ = _ := by
      unfold wholeSpaceThreeHeatKernelBound
      have he : r ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 4 : ℝ)) = r ^ (-(3 / 4 : ℝ)) := by
        rw [← Real.rpow_add hr]
        norm_num
      rw [← he]
      ring

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_projected_rough_heat_bound

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA
open MethbokeAddon.QuasiFeffermanA.LerayMultiplier
open QFA.Endpoints.Agmon (ComplexVector)
open QFA.Endpoints.Representation QFA.LC001SpectralReduction

/-- Scalar heat evolution and Leray projection commute on the real physical
L² space, because the Fourier Leray symbol is linear at every frequency. -/
theorem wholeSpaceThree_realHeat_leray_commute
    (t : ℝ) (ht : 0 ≤ t) (v : SpatialL2) :
    wholeSpaceThreeRealHeatCLM t ht (realLeray v) =
      realLeray (wholeSpaceThreeRealHeatCLM t ht v) := by
  apply complexifyL2LI.injective
  apply (Lp.fourierTransformₗᵢ Space ComplexVector).injective
  change 𝓕 (complexifyL2 (wholeSpaceThreeRealHeatCLM t ht (realLeray v))) =
    𝓕 (complexifyL2 (realLeray (wholeSpaceThreeRealHeatCLM t ht v)))
  rw [wholeSpaceThree_fourier_realHeatCLM, complexify_realLeray, complexify_realLeray,
    fourier_fourierLeray, fourier_fourierLeray, wholeSpaceThree_fourier_realHeatCLM]
  let f := 𝓕 (complexifyL2 v)
  apply Lp.ext
  filter_upwards [wholeSpaceThree_heat_frequency_ae t ht (frequencyLeray f),
    frequencyLeray_ae f, frequencyLeray_ae (wholeSpaceThreeHeatFrequency t ht f),
    wholeSpaceThree_heat_frequency_ae t ht f] with ξ h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  change ((Real.exp (-(t * ‖ξ‖ ^ 2)) : ℝ) : ℂ) • leraySymbol ξ (f ξ) =
    leraySymbol ξ (((Real.exp (-(t * ‖ξ‖ ^ 2)) : ℝ) : ℂ) • f ξ)
  rw [map_smul]

theorem wholeSpaceThree_realHeat_add (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (v : SpatialL2) :
    wholeSpaceThreeRealHeatCLM (s + t) (add_nonneg hs ht) v =
      wholeSpaceThreeRealHeatCLM s hs (wholeSpaceThreeRealHeatCLM t ht v) := by
  apply complexifyL2LI.injective
  apply (Lp.fourierTransformₗᵢ Space ComplexVector).injective
  change 𝓕 (complexifyL2 (wholeSpaceThreeRealHeatCLM (s + t) _ v)) =
    𝓕 (complexifyL2 (wholeSpaceThreeRealHeatCLM s hs (wholeSpaceThreeRealHeatCLM t ht v)))
  rw [wholeSpaceThree_fourier_realHeatCLM, wholeSpaceThree_fourier_realHeatCLM,
    wholeSpaceThree_fourier_realHeatCLM]
  exact wholeSpaceThree_heat_frequency_add s t hs ht _

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_realHeat_leray_commute
#print axioms Mejor.Fourierman.wholeSpaceThree_realHeat_add

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA
open QFA.Endpoints.Agmon (ComplexL2 ComplexVector)
open scoped ContDiff SchwartzMap InnerProductSpace

/-- On integrable physical data, the native Plancherel transform agrees
almost everywhere with the pointwise Fourier integral. -/
theorem wholeSpaceThree_fourier_L2_ae_eq_integral
    (f : Space → ComplexVector) (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    (fun ξ : Space => (𝓕 (hf₂.toLp f) : ComplexL2) ξ) =ᵐ[volume] 𝓕 f := by
  let L : Space →ₗ[ℝ] Space →ₗ[ℝ] ℝ := innerₗ Space
  have hL : Continuous (fun p : Space × Space => L p.1 p.2) := continuous_fst.inner continuous_snd
  have hchar := Real.continuous_fourierChar
  have hcont : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous hchar hL hf₁
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp (𝓕 (hf₂.toLp f) : ComplexL2)).locallyIntegrable (by norm_num)
  · exact hcont.locallyIntegrable
  · intro g hg hgcompact
    have hc : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgcompact.comp_left rfl
    have hs : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
    let ψ : 𝓢(Space, ℂ) := hc.toSchwartzMap hs
    have hp (x : Space) : ψ x = (g x : ℂ) := rfl
    have hflip : L.flip = L := by
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      change inner ℝ y x = inner ℝ x y
      exact real_inner_comm x y
    have hpair := VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (μ := (volume : Measure Space)) (ν := (volume : Measure Space))
      ((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ComplexVector →L[ℂ] ComplexVector).flip)
      hchar hL hf₁ ψ.integrable
    rw [hflip] at hpair
    change (∫ x, ψ x • (𝓕 f) x) = ∫ x, ((𝓕 ψ : 𝓢(Space, ℂ)) x) • f x at hpair
    have hEval := congrArg (fun U : 𝓢'(Space, ComplexVector) => U ψ)
      (Lp.fourier_toTemperedDistribution_eq (hf₂.toLp f))
    have hNative :
        (∫ x, (𝓕 ψ : 𝓢(Space, ℂ)) x • (hf₂.toLp f) x) =
          ∫ x, ψ x • (𝓕 (hf₂.toLp f) : ComplexL2) x := by
      simpa only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] using hEval
    have hrep : (∫ x, (𝓕 ψ : 𝓢(Space, ℂ)) x • (hf₂.toLp f) x) =
        ∫ x, (𝓕 ψ : 𝓢(Space, ℂ)) x • f x := by
      apply integral_congr_ae
      filter_upwards [hf₂.coeFn_toLp] with x hx
      rw [hx]
    have h := hNative.symm.trans (hrep.trans hpair.symm)
    have hr (r : ℝ) (z : ComplexVector) : r • z = (r : ℂ) • z := by
      apply PiLp.ext
      intro j
      change r • z j = (r : ℂ) * z j
      exact Complex.real_smul
    simpa only [hp, ← hr] using h

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_fourier_L2_ae_eq_integral

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA
open QFA.Endpoints.Agmon (ComplexL2 ComplexVector)
open QFA.Endpoints.Representation QFA.LC001SpectralReduction

/-- On integrable forcing that also lies in the native L² domain, the
Gaussian convolution realizes exactly the real physical heat operator. -/
theorem wholeSpaceThree_gaussian_convolution_eq_realHeat
    (t : ℝ) (ht : 0 < t) (f : Space → Space) (hfM : Measurable f)
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) (hf₃ : MemLp f (3 / 2) volume) :
    (fun x : Space => wholeSpaceThreeRealHeatCLM t ht.le (hf₂.toLp f) x)
      =ᵐ[volume] fun x => ∫ y, wholeSpaceThreeGaussian t (x - y) • f y := by
  let G (x : Space) := ∫ y, wholeSpaceThreeGaussian t (x - y) • f y
  have hk : Integrable (wholeSpaceThreeGaussian t) volume := by
    unfold wholeSpaceThreeGaussian
    exact (wholeSpaceThree_gaussian_integrable (Real.pi ^ 2 / t) (by positivity)).const_mul _
  have hG₁ : Integrable G volume := by
    have hh := hk.integrable_convolution (L := ContinuousLinearMap.lsmul ℝ ℝ) hf₁
    have he : G = convolution (wholeSpaceThreeGaussian t) f (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
      funext fun _ => Eq.symm (convolution_eq_swap (ContinuousLinearMap.lsmul ℝ ℝ))
    rw [he]
    exact hh
  have hG₂ : MemLp G 2 volume :=
    (wholeSpaceThree_gaussian_convolution_memLp t ht f hfM hf₃).1
  let v : SpatialL2 := hf₂.toLp f
  let w : SpatialL2 := hG₂.toLp G
  let lift (a : Space → Space) (x : Space) := complexifyVectorLI (a x)
  have liftLp (a : Space → Space) (h : MemLp a 2 volume) : MemLp (lift a) 2 volume :=
    complexifyVectorLI.toContinuousLinearMap.comp_memLp' h
  have repr (a : Space → Space) (h : MemLp a 2 volume) :
      complexifyL2 (h.toLp a) = (liftLp a h).toLp (lift a) := by
    apply Lp.ext
    filter_upwards [complexifyL2_ae (h.toLp a), h.coeFn_toLp, (liftLp a h).coeFn_toLp]
      with x ha hb hc
    rw [ha, hb, hc]
  have hLift (x : Space) : lift G x = ∫ y, wholeSpaceThreeGaussian t (x - y) • lift f y := by
    change complexifyVectorLI (∫ y, wholeSpaceThreeGaussian t (x - y) • f y) = _
    rw [← complexifyVectorLI.integral_comp_comm]
    simp only [map_smul]
    rfl
  have hv := wholeSpaceThree_fourier_L2_ae_eq_integral (lift f)
    (complexifyVectorLI.toContinuousLinearMap.integrable_comp hf₁) (liftLp f hf₂)
  have hw := wholeSpaceThree_fourier_L2_ae_eq_integral (lift G)
    (complexifyVectorLI.toContinuousLinearMap.integrable_comp hG₁) (liftLp G hG₂)
  rw [← repr f hf₂] at hv
  rw [← repr G hG₂] at hw
  have he : wholeSpaceThreeRealHeatCLM t ht.le v = w := by
    apply complexifyL2LI.injective
    apply (Lp.fourierTransformₗᵢ Space ComplexVector).injective
    change 𝓕 (complexifyL2 (wholeSpaceThreeRealHeatCLM t ht.le v)) = 𝓕 (complexifyL2 w)
    rw [wholeSpaceThree_fourier_realHeatCLM]
    apply Lp.ext
    filter_upwards [hv, hw, wholeSpaceThree_heat_frequency_ae t ht.le (𝓕 (complexifyL2 v))]
      with ξ h₁ h₂ h₃
    rw [h₃, show (𝓕 (complexifyL2 v) : ComplexL2) ξ = _ from h₁,
      show (𝓕 (complexifyL2 w) : ComplexL2) ξ = _ from h₂]
    rw [show lift G = _ from funext hLift, wholeSpaceThree_fourier_gaussian_convolution t ht
      (lift f) (complexifyVectorLI.toContinuousLinearMap.integrable_comp hf₁)]
  rw [show (fun x : Space => wholeSpaceThreeRealHeatCLM t ht.le (hf₂.toLp f) x) =
    (w : Space → Space) from congrArg (fun z : SpatialL2 => (z : Space → Space)) he]
  exact hG₂.coeFn_toLp

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_gaussian_convolution_eq_realHeat

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA
open MethbokeAddon.QuasiFeffermanA.LerayMultiplier

/-- On common integrable data, the rough forcing bound controls the native
projected heat operator itself at the full lag. -/
theorem wholeSpaceThree_native_projected_heat_rough_bound
    (r : ℝ) (hr : 0 < r) (f : Space → Space) (hfM : Measurable f)
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) (hf₃ : MemLp f (3 / 2) volume) :
    ‖wholeSpaceThreeHeatH1CLM (r + r) (add_pos hr hr) (realLeray (hf₂.toLp f))‖ ≤
      (Real.pi ^ (3 / 2 : ℝ) / ((6 / 5) * Real.pi) ^ (5 / 4 : ℝ)) *
        (r ^ (-(1 / 4 : ℝ)) + (Real.sqrt 2 * Real.pi) * r ^ (-(3 / 4 : ℝ))) *
          (eLpNorm f (3 / 2) volume).toReal := by
  obtain ⟨g, u, hg, hu, _, hb⟩ :=
    wholeSpaceThree_projected_rough_heat_bound r hr f hfM hf₃
  have he : g = wholeSpaceThreeRealHeatCLM r hr.le (hf₂.toLp f) :=
    Lp.ext (hg.trans (wholeSpaceThree_gaussian_convolution_eq_realHeat
      r hr f hfM hf₁ hf₂ hf₃).symm)
  have heq : wholeSpaceThreeHeatH1CLM (r + r) (add_pos hr hr) (realLeray (hf₂.toLp f)) = u := by
    apply physicalH1Velocity_injective
    rw [wholeSpaceThree_heatH1CLM_velocity, hu, he,
      wholeSpaceThree_realHeat_add r r hr.le hr.le, wholeSpaceThree_realHeat_leray_commute r hr.le (hf₂.toLp f)]
  rwa [heq]

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_native_projected_heat_rough_bound

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA
open MethbokeAddon.QuasiFeffermanA.LerayMultiplier

instance : Fact (1 ≤ (3 / 2 : ℝ≥0∞)) := ⟨by
  apply (ENNReal.toReal_le_toReal (by norm_num) (by finiteness)).mp
  norm_num [ENNReal.toReal_div]⟩

/-- At each spatial point the translated Gaussian pairs integrably with L³ᐟ² data. -/
theorem wholeSpaceThree_gaussian_pair_integrable
    (r : ℝ) (hr : 0 < r) {f : Space → Space} (hf : MemLp f (3 / 2) volume) (x : Space) :
    Integrable (fun y => wholeSpaceThreeGaussian r (x - y) • f y) volume := by
  let b := Real.pi ^ 2 / r
  let g (y : Space) := Real.exp (-b * ‖y‖ ^ 2)
  have hg : MemLp g 3 volume := by
    apply (integrable_norm_rpow_iff (p := 3)
      (show Continuous g by dsimp [g]; fun_prop).aestronglyMeasurable (by norm_num) (by norm_num)).mp
    have he (y : Space) : ‖g y‖ ^ (3 : ℝ≥0∞).toReal = Real.exp (-(3 * b) * ‖y‖ ^ 2) := by
      dsimp [g]
      rw [abs_of_pos (Real.exp_pos _)]
      norm_num
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    simp_rw [he]
    exact wholeSpaceThree_gaussian_integrable _ (by dsimp [b]; positivity)
  have hk : MemLp (wholeSpaceThreeGaussian r) 3 volume :=
    hg.const_mul ((Real.pi / r) ^ (3 / 2 : ℝ))
  have : ENNReal.HolderTriple 3 (3 / 2) 1 := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (by simp [ENNReal.add_eq_top, ENNReal.inv_eq_top])
      (by simp)).mp
    rw [ENNReal.toReal_add (by simp [ENNReal.inv_eq_top]) (by simp [ENNReal.inv_eq_top])]
    norm_num [ENNReal.toReal_div]⟩
  exact memLp_one_iff_integrable.mp
    (hf.smul (hk.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)))

/-- Gaussian convolution on physical L³ᐟ² equivalence classes. -/
noncomputable def wholeSpaceThreeGaussianL2CLM (r : ℝ) (hr : 0 < r) :
    Lp Space (3 / 2) (volume : Measure Space) →L[ℝ] SpatialL2 := by
  let G (f : Lp Space (3 / 2) (volume : Measure Space)) (x : Space) :=
    ∫ y, wholeSpaceThreeGaussian r (x - y) • f y
  have hh (f : Lp Space (3 / 2) (volume : Measure Space)) :=
    wholeSpaceThree_gaussian_convolution_memLp r hr f (Lp.stronglyMeasurable f).measurable (Lp.memLp f)
  let A (f : Lp Space (3 / 2) (volume : Measure Space)) := (hh f).1.toLp (G f)
  have repr (f : Lp Space (3 / 2) (volume : Measure Space)) :
      (A f : Space → Space) =ᵐ[volume] G f := (hh f).1.coeFn_toLp
  let L : Lp Space (3 / 2) (volume : Measure Space) →ₗ[ℝ] SpatialL2 :=
    { toFun := A
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [repr (f + g), Lp.coeFn_add (A f) (A g), repr f, repr g] with x h₁ h₂ h₃ h₄
        rw [h₁, h₂]
        change G (f + g) x = A f x + A g x
        rw [h₃, h₄]
        unfold G
        rw [← integral_add (wholeSpaceThree_gaussian_pair_integrable r hr (Lp.memLp f) x)
          (wholeSpaceThree_gaussian_pair_integrable r hr (Lp.memLp g) x)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add f g] with y hy
        rw [hy, Pi.add_apply, smul_add]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [repr (c • f), Lp.coeFn_smul c (A f), repr f] with x h₁ h₂ h₃
        rw [h₁]
        change G (c • f) x = (c • A f) x
        rw [h₂]
        change G (c • f) x = c • A f x
        rw [h₃]
        unfold G
        rw [← integral_smul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c f] with y hy
        rw [hy, Pi.smul_apply, smul_comm] }
  let C := (Real.pi ^ (3 / 2 : ℝ) / ((6 / 5) * Real.pi) ^ (5 / 4 : ℝ)) *
    r ^ (-(1 / 4 : ℝ))
  apply L.mkContinuous C
  intro f
  change ‖(hh f).1.toLp (G f)‖ ≤ C * ‖f‖
  rw [Lp.norm_toLp, Lp.norm_def]
  have h := ENNReal.toReal_mono
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp f).eLpNorm_lt_top).ne (hh f).2
  change (eLpNorm (G f) 2 volume).toReal ≤
    (ENNReal.ofReal C * eLpNorm f (3 / 2) volume).toReal at h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (show 0 ≤ C by dsimp [C]; positivity)] at h

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThreeGaussianL2CLM

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA
open MethbokeAddon.QuasiFeffermanA.LerayMultiplier

theorem wholeSpaceThree_gaussianL2CLM_ae (r : ℝ) (hr : 0 < r)
    (f : Lp Space (3 / 2) (volume : Measure Space)) :
    (wholeSpaceThreeGaussianL2CLM r hr f : Space → Space) =ᵐ[volume]
      (fun x => ∫ y, wholeSpaceThreeGaussian r (x - y) • f y) :=
  (wholeSpaceThree_gaussian_convolution_memLp r hr f (Lp.stronglyMeasurable f).measurable
    (Lp.memLp f)).1.coeFn_toLp

/-- Projected heat at full lag r+r, defined for every L³ᐟ² forcing class. -/
noncomputable def wholeSpaceThreeRoughHeatH1CLM (r : ℝ) (hr : 0 < r) :
    Lp Space (3 / 2) (volume : Measure Space) →L[ℝ] PhysicalH1 :=
  (wholeSpaceThreeHeatH1CLM r hr).comp (realLerayCLM.comp (wholeSpaceThreeGaussianL2CLM r hr))

theorem wholeSpaceThree_roughHeatH1CLM_bound (r : ℝ) (hr : 0 < r)
    (f : Lp Space (3 / 2) (volume : Measure Space)) :
    Solenoidal (physicalH1Velocity (wholeSpaceThreeRoughHeatH1CLM r hr f)) ∧
      ‖wholeSpaceThreeRoughHeatH1CLM r hr f‖ ≤
        (Real.pi ^ (3 / 2 : ℝ) / ((6 / 5) * Real.pi) ^ (5 / 4 : ℝ)) *
          (r ^ (-(1 / 4 : ℝ)) + (Real.sqrt 2 * Real.pi) * r ^ (-(3 / 4 : ℝ))) * ‖f‖ := by
  obtain ⟨g, u, hg, hu, hsol, hbound⟩ := wholeSpaceThree_projected_rough_heat_bound
    r hr f (Lp.stronglyMeasurable f).measurable (Lp.memLp f)
  have he : wholeSpaceThreeGaussianL2CLM r hr f = g :=
    Lp.ext ((wholeSpaceThree_gaussianL2CLM_ae r hr f).trans hg.symm)
  have heq : wholeSpaceThreeRoughHeatH1CLM r hr f = u := by
    apply physicalH1Velocity_injective
    change physicalH1Velocity (wholeSpaceThreeHeatH1CLM r hr
      (realLeray (wholeSpaceThreeGaussianL2CLM r hr f))) = _
    rw [he, wholeSpaceThree_heatH1CLM_velocity, hu]
  rw [heq, Lp.norm_def f]
  exact ⟨hsol, hbound⟩

/-- On the common integrable and square-integrable domain this extension
recovers the native full-lag projected heat evolution in H¹. -/
theorem wholeSpaceThree_roughHeatH1CLM_eq_native (r : ℝ) (hr : 0 < r)
    (f : Lp Space (3 / 2) (volume : Measure Space))
    (hf₁ : Integrable (f : Space → Space) volume) (hf₂ : MemLp (f : Space → Space) 2 volume) :
    wholeSpaceThreeRoughHeatH1CLM r hr f =
      wholeSpaceThreeHeatH1CLM (r + r) (add_pos hr hr) (realLeray (hf₂.toLp f)) := by
  have he : wholeSpaceThreeGaussianL2CLM r hr f = wholeSpaceThreeRealHeatCLM r hr.le (hf₂.toLp f) :=
    Lp.ext ((wholeSpaceThree_gaussianL2CLM_ae r hr f).trans
      (wholeSpaceThree_gaussian_convolution_eq_realHeat r hr f
        (Lp.stronglyMeasurable f).measurable hf₁ hf₂ (Lp.memLp f)).symm)
  apply physicalH1Velocity_injective
  change physicalH1Velocity (wholeSpaceThreeHeatH1CLM r hr
    (realLeray (wholeSpaceThreeGaussianL2CLM r hr f))) = _
  rw [he, wholeSpaceThree_heatH1CLM_velocity, wholeSpaceThree_heatH1CLM_velocity,
    wholeSpaceThree_realHeat_add r r hr.le hr.le,
    wholeSpaceThree_realHeat_leray_commute r hr.le (hf₂.toLp f)]

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_roughHeatH1CLM_bound
#print axioms Mejor.Fourierman.wholeSpaceThree_roughHeatH1CLM_eq_native

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA

/-- Gaussian smoothing of rough data can be split at any positive lag.
After the first lag the evolution takes place in native physical L². -/
theorem wholeSpaceThree_gaussianL2CLM_add (a t : ℝ) (ha : 0 < a) (ht : 0 ≤ t)
    (f : Lp Space (3 / 2) (volume : Measure Space)) :
    wholeSpaceThreeGaussianL2CLM (t + a) (add_pos_of_nonneg_of_pos ht ha) f =
      wholeSpaceThreeRealHeatCLM t ht (wholeSpaceThreeGaussianL2CLM a ha f) := by
  let S := wholeSpaceThreeGaussianL2CLM (t + a) (add_pos_of_nonneg_of_pos ht ha)
  let R := (wholeSpaceThreeRealHeatCLM t ht).comp (wholeSpaceThreeGaussianL2CLM a ha)
  change S f = R f
  apply Lp.induction (by finiteness) (fun g => S g = R g) _ _ _ f
  · intro c s hs hμ
    rw [Lp.simpleFunc.coe_indicatorConst]
    let g := indicatorConstLp (3 / 2) hs hμ.ne c
    have hg (p : ℝ≥0∞) : MemLp (g : Space → Space) p volume :=
      (memLp_congr_ae indicatorConstLp_coeFn).mpr (memLp_indicator_const p hs c (Or.inr hμ.ne))
    have common (r : ℝ) (hr : 0 < r) :
        wholeSpaceThreeGaussianL2CLM r hr g = wholeSpaceThreeRealHeatCLM r hr.le ((hg 2).toLp g) :=
      Lp.ext ((wholeSpaceThree_gaussianL2CLM_ae r hr g).trans
        (wholeSpaceThree_gaussian_convolution_eq_realHeat r hr g (Lp.stronglyMeasurable g).measurable
          (memLp_one_iff_integrable.mp (hg 1)) (hg 2) (Lp.memLp g)).symm)
    change wholeSpaceThreeGaussianL2CLM (t + a) _ g =
      wholeSpaceThreeRealHeatCLM t ht (wholeSpaceThreeGaussianL2CLM a ha g)
    rw [common (t + a), common a, wholeSpaceThree_realHeat_add t a ht ha.le]
  · intro g h hg hh _ eg eh
    simp only [map_add, eg, eh]
  · exact isClosed_eq S.continuous R.continuous

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_gaussianL2CLM_add

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA
open MethbokeAddon.QuasiFeffermanA.LerayMultiplier

theorem wholeSpaceThree_roughHeatH1CLM_split {a t : ℝ} (ha : 0 < a) (ht : a ≤ t)
    (f : Lp Space (3 / 2) (volume : Measure Space)) :
    wholeSpaceThreeRoughHeatH1CLM t (ha.trans_le ht) f =
      wholeSpaceThreeHeatH1CLM (t + (t - a)) (by linarith)
        (realLeray (wholeSpaceThreeGaussianL2CLM a ha f)) := by
  have he : wholeSpaceThreeGaussianL2CLM t (ha.trans_le ht) f =
      wholeSpaceThreeRealHeatCLM (t - a) (sub_nonneg.mpr ht) (wholeSpaceThreeGaussianL2CLM a ha f) := by
    simpa only [sub_add_cancel] using wholeSpaceThree_gaussianL2CLM_add a (t - a) ha (sub_nonneg.mpr ht) f
  change wholeSpaceThreeHeatH1CLM t (ha.trans_le ht) (realLeray (wholeSpaceThreeGaussianL2CLM t (ha.trans_le ht) f)) = _
  rw [he, ← wholeSpaceThree_realHeat_leray_commute, wholeSpaceThree_heatH1_add t (t - a) (ha.trans_le ht) (sub_nonneg.mpr ht)]

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_roughHeatH1CLM_split

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA
open MethbokeAddon.QuasiFeffermanA.LerayMultiplier

/-- On positive half-lags the rough heat operator varies continuously in
operator norm, so it can also act continuously on time-dependent forcing. -/
theorem wholeSpaceThree_roughHeatH1CLM_continuous :
    Continuous (fun t : Set.Ioi (0 : ℝ) => wholeSpaceThreeRoughHeatH1CLM t.1 t.2) := by
  refine (Metric.continuous_iff (f := fun t : Set.Ioi (0 : ℝ) => wholeSpaceThreeRoughHeatH1CLM t.1 t.2)).2 ?_
  intro t ε hε
  have htpos : 0 < t.val := t.property
  let a := t.val / 2
  have ha : 0 < a := by dsimp [a]; linarith [htpos]
  have hat : a ≤ t.val := by dsimp [a]; linarith [htpos]
  let J := realLerayCLM.comp (wholeSpaceThreeGaussianL2CLM a ha)
  let K := 2 * ‖wholeSpaceThreeHeatH1CLM (a / 2) (by positivity)‖ * (a / 2)⁻¹ * ‖J‖
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨min a (ε / (K + 1)), lt_min ha (by positivity), ?_⟩
  intro s hs
  have hdist : |s.val - t.val| < min a (ε / (K + 1)) := by simpa only [Subtype.dist_eq, Real.dist_eq] using hs
  have has : a ≤ s.val := by
    have hh := (abs_lt.mp (hdist.trans_le (min_le_left _ _))).1
    dsimp [a] at hh ⊢
    linarith
  rw [dist_eq_norm (wholeSpaceThreeRoughHeatH1CLM s.val s.property) (wholeSpaceThreeRoughHeatH1CLM t.val t.property)]
  have hb : ‖wholeSpaceThreeRoughHeatH1CLM s.val s.property -
      wholeSpaceThreeRoughHeatH1CLM t.val t.property‖ ≤ |s.val - t.val| * K := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (abs_nonneg _) hK)
    intro f
    rw [sub_apply, wholeSpaceThree_roughHeatH1CLM_split ha has,
      wholeSpaceThree_roughHeatH1CLM_split ha hat]
    have h := wholeSpaceThree_heatH1_time_lipschitz (a := a / 2) (s := s.val + (s.val - a))
      (t := t.val + (t.val - a)) (by positivity) (by linarith) (by linarith) (J f)
    have he : |s.val + (s.val - a) - (t.val + (t.val - a))| = 2 * |s.val - t.val| := by
      rw [show s.val + (s.val - a) - (t.val + (t.val - a)) = 2 * (s.val - t.val) by ring, abs_mul]
      norm_num
    rw [he] at h
    refine h.trans ?_
    dsimp only [K]
    calc
      _ ≤ ‖wholeSpaceThreeHeatH1CLM (a / 2) (by positivity)‖ *
          (2 * |s.val - t.val| * (a / 2)⁻¹ * (‖J‖ * ‖f‖)) := by
        gcongr
        exact J.le_opNorm f
      _ = _ := by ring
  refine hb.trans_lt ?_
  have hsmall := (lt_div_iff₀ (show 0 < K + 1 by positivity)).mp (hdist.trans_le (min_le_right _ _))
  linarith [abs_nonneg (s.val - t.val)]

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_roughHeatH1CLM_continuous

namespace Mejor.Fourierman

/-- At the Fourierman weight the radial Jacobian cancels exactly. This is
the squared Cauchy–Schwarz kernel for heat smoothing into Fourier L¹. -/
theorem fourierman_heat_radial_mass
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {b : ℝ} (hb : 0 < b) :
    Integrable (fun ξ : E => Real.exp (-b * ‖ξ‖ ^ 2) / ‖ξ‖ ^ (Module.finrank ℝ E - 1)) μ ∧
    (∫ ξ : E, Real.exp (-b * ‖ξ‖ ^ 2) / ‖ξ‖ ^ (Module.finrank ℝ E - 1) ∂μ) =
      (Module.finrank ℝ E : ℝ) * μ.real (Metric.ball 0 1) * (Real.sqrt (Real.pi / b) / 2) := by
  let k (r : ℝ) := Real.exp (-b * r ^ 2) / r ^ (Module.finrank ℝ E - 1)
  have he : Set.EqOn (fun r : ℝ => r ^ (Module.finrank ℝ E - 1) • k r)
      (fun r => Real.exp (-b * r ^ 2)) (Set.Ioi 0) := by
    intro r hr
    change r ^ _ * (Real.exp (-b * r ^ 2) / r ^ _) = _
    field_simp [pow_ne_zero _ (ne_of_gt (show 0 < r from hr))]
  constructor
  · exact (integrable_fun_norm_addHaar μ (f := k)).mpr
      ((integrableOn_congr_fun he measurableSet_Ioi).mpr (integrableOn_Ioi_exp_neg_mul_sq_iff.mpr hb))
  · change (∫ ξ : E, k ‖ξ‖ ∂μ) = _
    rw [integral_fun_norm_addHaar, setIntegral_congr_fun measurableSet_Ioi he, integral_gaussian_Ioi]
    simp [nsmul_eq_mul, smul_eq_mul, mul_assoc]

end Mejor.Fourierman

#print axioms Mejor.Fourierman.fourierman_heat_radial_mass

namespace Mejor.Fourierman

/-- At the dimensional Fourierman weight, positive-time heat makes the
Fourier amplitude integrable with a quarter-power loss in the heat lag. -/
theorem fourierman_euclidean_heat_fourierL1
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [NormedAddCommGroup F]
    (μ : Measure E) [μ.IsAddHaarMeasure] {b : ℝ} (hb : 0 < b) (f : E → F)
    (hQ : Integrable (fun ξ => ‖ξ‖ ^ (Module.finrank ℝ E - 1) * ‖f ξ‖ ^ 2) μ) :
    Integrable (fun ξ => Real.exp (-b * ‖ξ‖ ^ 2) * ‖f ξ‖) μ ∧
    (∫ ξ, Real.exp (-b * ‖ξ‖ ^ 2) * ‖f ξ‖ ∂μ) ≤
      Real.sqrt ((Module.finrank ℝ E : ℝ) * μ.real (Metric.ball 0 1) *
        (Real.sqrt (Real.pi / (2 * b)) / 2)) *
      Real.sqrt (∫ ξ, ‖ξ‖ ^ (Module.finrank ℝ E - 1) * ‖f ξ‖ ^ 2 ∂μ) := by
  let m := Module.finrank ℝ E - 1
  let K (ξ : E) := Real.exp (-(2 * b) * ‖ξ‖ ^ 2) / ‖ξ‖ ^ m
  let Q (ξ : E) := ‖ξ‖ ^ m * ‖f ξ‖ ^ 2
  obtain ⟨hK, hmass⟩ := fourierman_heat_radial_mass μ (b := 2 * b) (by positivity)
  have hk (ξ : E) : 0 ≤ K ξ := by dsimp [K]; positivity
  have hq (ξ : E) : 0 ≤ Q ξ := by dsimp [Q]; positivity
  have hsqrt {g : E → ℝ} (hg : Integrable g μ) (hn : ∀ ξ, 0 ≤ g ξ) :
      MemLp (fun ξ => Real.sqrt (g ξ)) 2 μ := by
    apply (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable hg.1)).mpr
    simpa only [Real.sq_sqrt (hn _)] using hg
  have hks := hsqrt (g := K) hK hk
  have hqs := hsqrt (g := Q) hQ hq
  have hne : ∀ᵐ ξ ∂μ, ξ ≠ (0 : E) := ae_iff.mpr (by simp)
  have he : (fun ξ => Real.sqrt (K ξ) * Real.sqrt (Q ξ)) =ᵐ[μ]
      (fun ξ => Real.exp (-b * ‖ξ‖ ^ 2) * ‖f ξ‖) := by
    filter_upwards [hne] with ξ h
    have hpow : Real.exp (-(2 * b) * ‖ξ‖ ^ 2) = Real.exp (-b * ‖ξ‖ ^ 2) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [← Real.sqrt_mul (hk ξ)]
    dsimp only [K, Q]
    rw [hpow, ← Real.sqrt_sq (mul_nonneg (Real.exp_pos _).le (norm_nonneg (f ξ)))]
    congr 1
    field_simp [norm_ne_zero_iff.mpr h]
  refine ⟨(hks.integrable_mul hqs).congr he, ?_⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ)
    (Real.holderConjugate_iff.mpr (by norm_num) : (2 : ℝ).HolderConjugate 2)
    (Filter.Eventually.of_forall fun ξ => Real.sqrt_nonneg (K ξ))
    (Filter.Eventually.of_forall fun ξ => Real.sqrt_nonneg (Q ξ))
    (by simpa only [ENNReal.ofReal_ofNat] using hks) (by simpa only [ENNReal.ofReal_ofNat] using hqs)
  rw [← integral_congr_ae he]
  simpa only [Real.rpow_two, Real.sq_sqrt (hk _), Real.sq_sqrt (hq _), ← Real.sqrt_eq_rpow,
    show (∫ ξ, K ξ ∂μ) = _ from hmass] using h

end Mejor.Fourierman

#print axioms Mejor.Fourierman.fourierman_euclidean_heat_fourierL1
