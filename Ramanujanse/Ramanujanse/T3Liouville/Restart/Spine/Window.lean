import Ramanujanse.T3Liouville.Restart.Spine.Compact
import Ramanujanse.T3Liouville.Restart.Spine.Stable
import SingularClosure.SmoothDatumSobolev
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! R09 on a finite slab. Both the initial datum and the physical cutoff
may move. The fixed reference front supplies the uniform error constants. -/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory SingularClosure
open MethbokeAddon.EhrenfestObstruction MethbokeAddon.WeakFouriermanB
open AttackOnStokes.XRegular
open scoped Topology Interval

namespace T3Liouville.R89

set_option maxHeartbeats 1500000

private def gradSq (v : H1) : ℝ :=
  ‖v‖ ^ 2 - ‖torusSobolevInclusion 0 v‖ ^ 2

private theorem gradSq_cont : Continuous gradSq :=
  (continuous_norm.pow 2).sub ((torusSobolevInclusion 0).continuous.norm.pow 2)

private theorem gradSq_finite (N : ℕ) (c : FourierCoeff) :
    gradSq (finiteSobolev 1 N c) = coefficientDissipation N c := by
  have he : torusSobolevInclusion 0 (finiteSobolev 1 N c) = finiteSobolev 0 N c := by
    apply Subtype.ext
    rw [torusSobolevInclusion_coeff] <;> rfl
  have h0 : ‖finiteSobolev 0 N c‖ ^ 2 = coefficientEnergy N c := by
    rw [finiteSobolev_norm_sq]
    simp only [pow_zero, one_mul, coefficientEnergy]
  unfold gradSq
  rw [he, finiteSobolev_H1_norm_sq, h0, add_sub_cancel_left]

private theorem cutoff_smooth (a : SmoothDatum) :
    ∃ z : H1, Tendsto (fun n : ℕ => finiteSobolev 1 (n+1) (datumFourierCoeff a.val))
      atTop (𝓝 z) := by
  let c := smoothDatumSobolev 2 a.val a.property.smooth a.property.periodic
  let z := torusSobolevInclusion 1 c
  have hz : z.val = datumFourierCoeff a.val := torusSobolevInclusion_coeff 1 c
  have hz0 : ∀ i : Fin 3, z.val 0 i = 0 := by
    rw [hz]
    exact smoothSigmaZero_fourier_meanZero a.property
  have he (n : ℕ) : finiteSobolev 1 (n+1) (datumFourierCoeff a.val) =
      torusSobolevCutoff 1 (n+1) z := by
    apply Subtype.ext
    rw [finiteSobolev_coeff, torusSobolevCutoff_eq_galerkinCutoff 1 (n+1) z hz0, hz]
  refine ⟨z, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have hu : Tendsto (fun n : ℕ => (((n+1 : ℕ) : ℝ))⁻¹ * ‖c‖) atTop (𝓝 0) := by
    simpa only [one_div, Nat.cast_add, Nat.cast_one, zero_mul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const ‖c‖
  refine squeeze_zero (fun _ => dist_nonneg) ?_ hu
  intro n
  rw [he, dist_comm, dist_eq_norm]
  exact torusSobolevInclusion_tail 1 (n+1) (Nat.succ_pos n) c

private theorem error_distance (ν : ℝ) (hν : 0 < ν) (b : SmoothDatum)
    (u : Velocity) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    dist (finiteSobolev 1 (n+1) (datumFourierCoeff (u t)))
      ((canonicalFamily ν hν b n).sobolevState 1 t) ^ 2 ≤
    2 * coefficientDissipation (n+1) (canonicalErrorCoeff ν hν b u n t) := by
  let g := canonicalFamily ν hν b n
  let e := canonicalErrorCoeff ν hν b u n t
  have he : g.sobolevState 1 t - finiteSobolev 1 (n+1) (datumFourierCoeff (u t)) =
      finiteSobolev 1 (n+1) e := by
    apply Subtype.ext
    change (g.sobolevState 1 t).val - cutoffCoeff (n+1) (datumFourierCoeff (u t)) =
      cutoffCoeff (n+1) e
    rw [g.sobolevState_coeff 1 ht]
    change e = cutoffCoeff (n+1) e
    funext k i
    by_cases hk : k ∈ cutoffModes (n+1)
    · exact (cutoffCoeff_apply_of_mem e hk i).symm
    · exact (canonicalErrorCoeff_support ν hν b u n t ht k hk i).trans
        (cutoffCoeff_apply_of_not_mem e hk i).symm
  rw [dist_comm, dist_eq_norm, he, finiteSobolev_H1_norm_sq]
  exact (add_le_add (coefficientEnergy_le_dissipation (n+1) e) le_rfl).trans_eq
    (two_mul _).symm

variable {ι : Type} {l : Filter ι} {ν : ℝ} {hν : 0 < ν}

/-- For each time in the slab, the strong H¹ error tends to zero against
the projected reference. The reference itself converges by its H² tail. -/
private theorem grad_limit (a : SmoothDatum) (T : ℝ) (hT : 0 < T)
    (u : Velocity) (p : Pressure) (H : InitialClassicalFront ν (T+1) a.val u p)
    (n : ι → ℕ) (b : ι → SmoothDatum) (hn : Tendsto n l atTop)
    (hnear : Tendsto (fun i => coefficientDissipation (n i+1)
      (state ν hν (b i) (n i) 0 - state ν hν a (n i) 0)) l (𝓝 0))
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    ∃ d : ℝ, Tendsto (fun i => canonicalD ν hν (b i) (n i) t) l (𝓝 d) := by
  have hu := initial_front_smooth_slices ν (T+1) a.val u p H t
    ⟨ht.1, ht.2.trans_lt (lt_add_one T)⟩
  obtain ⟨z, hz⟩ := cutoff_smooth ⟨u t, hu⟩
  let f := fun i => finiteSobolev 1 (n i+1) (datumFourierCoeff (u t))
  let g := fun i => (canonicalFamily ν hν (b i) (n i)).sobolevState 1 t
  have hf : Tendsto f l (𝓝 z) := hz.comp hn
  have hg : Tendsto g l (𝓝 z) := by
    apply hf.congr_dist
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ, hδ, hc⟩ := slab_close ν hν a T hT u p H (ε^2 / 4) (by positivity)
    filter_upwards [hn.eventually hc, hnear.eventually (Iio_mem_nhds hδ)] with i hi hsmall
    have hbound : dist (f i) (g i) ^ 2 ≤ 2 * (ε^2 / 4) :=
      (error_distance ν hν (b i) u (n i) t ht.1).trans
        (mul_le_mul_of_nonneg_left (hi (b i) (le_of_lt hsmall) t ht) zero_le_two)
    change dist (dist (f i) (g i)) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    exact (sq_lt_sq₀ dist_nonneg hε.le).mp (by nlinarith only [hbound, sq_pos_of_pos hε])
  refine ⟨gradSq z, ((gradSq_cont.tendsto z).comp hg).congr' ?_⟩
  exact Eventually.of_forall fun i =>
    gradSq_finite (n i+1) (state ν hν (b i) (n i) t)

private theorem paid_integral (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    (n : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    paid ν hν a n T = ∫ t in Icc (0 : ℝ) T, canonicalD ν hν a n t ^ 2 / ν ^ 3 := by
  let f := fun t => canonicalD ν hν a n t ^ 2 / ν ^ 3
  have hc : ContinuousOn f (Icc 0 T) :=
    (((canonicalD_continuousOn ν hν a n).pow 2).div_const _).mono (fun _ ht => ht.1)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := paid ν hν a n) (f' := f) hT
    ((paid_continuous ν hν a n).mono (fun _ ht => ht.1))
    (fun t ht => paid_deriv ν hν a n t ht.1) (hc.intervalIntegrable_of_Icc hT)
  rw [paid_zero, sub_zero, intervalIntegral.integral_of_le hT] at he
  rw [integral_Icc_eq_integral_Ioc]
  exact he.symm

/-- A moving projected datum has a finite limiting payment on every fixed
positive window. The dominator is uniform over the varying inputs. -/
theorem window_limit [l.IsCountablyGenerated] (hnse : NSE_B ν) (a : SmoothDatum)
    (n : ι → ℕ) (b : ι → SmoothDatum) (hn : Tendsto n l atTop)
    (hnear : Tendsto (fun i => coefficientDissipation (n i+1)
      (state ν hν (b i) (n i) 0 - state ν hν a (n i) 0)) l (𝓝 0))
    (T : ℝ) (hT : 0 < T) :
    ∃ L : ℝ, Tendsto (fun i => paid ν hν (b i) (n i) T) l (𝓝 L) := by
  classical
  obtain ⟨u, p, hu⟩ := hnse a.val a.property
  have H := global_smooth_to_initial_front ν (T+1) a.val u p hu
  have hd : ∀ t : ℝ, ∃ d : ℝ, t ∈ Icc (0 : ℝ) T →
      Tendsto (fun i => canonicalD ν hν (b i) (n i) t) l (𝓝 d) := by
    intro t
    by_cases ht : t ∈ Icc (0 : ℝ) T
    · obtain ⟨d, hl⟩ := grad_limit (hν := hν) a T hT u p H n b hn hnear t ht
      exact ⟨d, fun _ => hl⟩
    · exact ⟨0, fun h => (ht h).elim⟩
  choose d hconv using hd
  let F : ι → ℝ → ℝ := fun i t => canonicalD ν hν (b i) (n i) t ^ 2 / ν ^ 3
  let f : ℝ → ℝ := fun t => d t ^ 2 / ν ^ 3
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) T)
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have hm : ∀ᶠ i in l, AEStronglyMeasurable (F i) μ := by
    refine Eventually.of_forall fun i => ?_
    have hc : ContinuousOn (F i) (Icc 0 T) :=
      (((canonicalD_continuousOn ν hν (b i) (n i)).pow 2).div_const _).mono (fun _ ht => ht.1)
    exact hc.aestronglyMeasurable measurableSet_Icc
  obtain ⟨δ, B, hδ, hstable⟩ := slab_stable ν hν hnse a T hT
  have hb : ∃ C : ℝ, ∀ᶠ i in l, ∀ᵐ t ∂μ, ‖F i t‖ ≤ C := by
    refine ⟨B^2 / ν^3, ?_⟩
    filter_upwards [hn.eventually hstable, hnear.eventually (Iio_mem_nhds hδ)] with i hi hi0
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hz := canonicalD_nonneg ν hν (b i) (n i) t
    have hp : 0 ≤ F i t := div_nonneg (sq_nonneg _) (pow_nonneg hν.le 3)
    rw [Real.norm_eq_abs, abs_of_nonneg hp]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hz (hi (b i) (le_of_lt hi0) t ht) 2) (pow_nonneg hν.le 3)
  have hl : ∀ᵐ t ∂μ, Tendsto (fun i => F i t) l (𝓝 (f t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact ((hconv t ht).pow 2).div_const (ν^3)
  refine ⟨∫ t, f t ∂μ, (tendsto_integral_filter_of_norm_le_const hm hb hl).congr' ?_⟩
  exact Eventually.of_forall fun i => (paid_integral ν hν (b i) (n i) hT.le).symm

end T3Liouville.R89
end
