import Spine.Bridges.WR05C_L5_TRACE_Native
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

namespace AttackOnStokes.Bridges.EuclideanDensity
open MeasureTheory Set Filter FourierTrace
open scoped ENNReal Interval Topology InnerProductSpace ContDiff
noncomputable section
variable {d : ℕ}

def annular (g : Euclidean d → Velocity d) : Prop :=
  ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ ∃ η > 0, ∀ ξ ∈ Metric.ball 0 η, g ξ=0

def core : Set (Field (euclidean d)) := {f | ∃ g, (fun ξ => f ξ) =ᵐ[volume] g ∧ annular g}

private def bump (d n : ℕ) : ContDiffBump (0 : Euclidean d) :=
  ⟨((n:ℝ)+1)⁻¹,2*((n:ℝ)+1)⁻¹,by positivity,by
    have hp : 0 < ((n:ℝ)+1)⁻¹ := by positivity
    linarith⟩

private def outside (n : ℕ) (g : Euclidean d → Velocity d) (ξ : Euclidean d) := (1-bump d n ξ) • g ξ

private theorem outside_annular (n : ℕ) {g : Euclidean d → Velocity d} (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
    annular (outside n g) := by
  change annular (fun ξ => (1-bump d n ξ) • g ξ)
  have smooth : ContDiff ℝ ∞ (fun ξ : Euclidean d => (1-bump d n ξ) • g ξ) := (contDiff_const.sub (bump d n).contDiff).smul hg
  have compact : HasCompactSupport (fun ξ : Euclidean d => (1-bump d n ξ) • g ξ) := hs.smul_left (f:=fun ξ : Euclidean d => 1-bump d n ξ)
  refine ⟨smooth,compact, (bump d n).rIn,(bump d n).rIn_pos,?_⟩
  intro ξ h; simp [(bump d n).one_of_mem_closedBall (Metric.ball_subset_closedBall h)]

private theorem norm_sq (x : Field (euclidean d)) : ‖x‖^2 = ∫ ξ, ‖x ξ‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  exact integral_congr_ae (.of_forall fun _ => real_inner_self_eq_norm_sq _)

/-- Removing a shrinking smooth neighborhood of the origin loses no
Lebesgue L² mass in positive dimension. -/
theorem remove_origin (hd : 0 < d) {f : Field (euclidean d)} {g : Euclidean d → Velocity d}
    (hfg : (fun ξ => f ξ) =ᵐ[volume] g) (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
    f ∈ closure (core (d:=d)) := by
  let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have hm (n : ℕ) : MemLp (outside n g) 2 volume :=
    (outside_annular n hg hs).1.continuous.memLp_of_hasCompactSupport (outside_annular n hg hs).2.1
  let p (n : ℕ) : Field (euclidean d) := (hm n).toLp (outside n g)
  have hc n : p n ∈ core := ⟨outside n g,(hm n).coeFn_toLp,outside_annular n hg hs⟩
  let err (n : ℕ) (ξ : Euclidean d) := (bump d n ξ)^2*‖g ξ‖^2
  have E n : ‖p n-f‖^2 = ∫ ξ, err n ξ := by
    rw [norm_sq]; apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (p n) f,(hm n).coeFn_toLp,hfg] with ξ h hr hf
    rw [h]; change ‖p n ξ - f ξ‖^2 = _
    rw [show p n ξ = outside n g ξ from hr,hf]
    have eq : outside n g ξ-g ξ = (-(bump d n ξ)) • g ξ := by simp [outside,sub_smul]
    rw [eq,norm_smul,norm_neg,mul_pow,Real.norm_of_nonneg (bump d n).nonneg]
  have lim : Tendsto (fun n => ∫ ξ, err n ξ) atTop (𝓝 0) := by
    have mg : MemLp g 2 volume := (Lp.memLp f).ae_eq hfg
    have he := tendsto_integral_of_dominated_convergence (μ:=volume) (F:=err) (f:=fun _ => 0) (fun ξ => ‖g ξ‖^2)
      (fun n => (((bump d n).continuous.pow 2).mul (hg.continuous.norm.pow 2)).aestronglyMeasurable) (mg.integrable_norm_pow (p:=2) (by decide)) ?_ ?_
    · simpa using he
    · intro n; filter_upwards with ξ
      change ‖(bump d n ξ)^2*‖g ξ‖^2‖ ≤ _
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      apply mul_le_of_le_one_left (sq_nonneg _)
      simpa using pow_le_pow_left₀ (bump d n).nonneg ((bump d n).le_one (x:=ξ)) 2
    · have off : ∀ᵐ ξ ∂(volume : Measure (Euclidean d)), ξ ≠ 0 := by
        rw [ae_iff]; simp
      filter_upwards [off] with ξ hξ
      apply tendsto_const_nhds.congr'
      have hn : Tendsto (fun n : ℕ => 2*((n:ℝ)+1)⁻¹) atTop (𝓝 0) := by
        simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul 2
      filter_upwards [hn.eventually_lt_const (norm_pos_iff.mpr hξ)] with n h
      have hh : (bump d n).rOut ≤ dist ξ 0 := by simpa [bump,dist_zero_right] using h.le
      simp [err,(bump d n).zero_of_le_dist hh]
  have tend : Tendsto p atTop (𝓝 f) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have he := Real.continuous_sqrt.continuousAt.tendsto.comp lim
    simpa only [Real.sqrt_zero,← E,Real.sqrt_sq (norm_nonneg _),Function.comp_def] using he
  exact mem_closure_of_tendsto tend (Eventually.of_forall hc)

theorem dense (hd : 0 < d) : Dense (core (d:=d)) := by
  have h := Lp.dense_hasCompactSupport_contDiff (F:=Velocity d) (E:=Euclidean d) (μ:=volume) (p:=2) (by decide)
  intro x
  have sub : {f : Field (euclidean d) | ∃ (g : Euclidean d → Velocity d), f =ᵐ[volume] g ∧ HasCompactSupport g ∧ ContDiff ℝ ∞ g} ⊆ closure (core (d:=d)) := by
    rintro f ⟨g,he,hs,hg⟩; exact remove_origin hd he hg hs
  exact closure_minimal sub isClosed_closure (h x)

#print axioms dense
end
end AttackOnStokes.Bridges.EuclideanDensity
