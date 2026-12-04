import Spine.Bridges.O3EuclideanCurlCore
import Spine.Bridges.O3ErrorGradient
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# O3.4: extend the original weak spatial tests on the whole space

A smooth spatial test with its value and first derivatives in L² is
not required to have compact support. Expanding one fixed smooth bump
gives literal compact tests; its first derivatives are uniformly
bounded and eventually vanish at each fixed spatial point.

Pass the actual divergence and gradient identities by dominated
convergence in their L² pairings. No higher regularity of the weak
energy field is used. Pressure and the reference derivative tests can
use this extension when their stated finite-energy jets are supplied.

Uncompiled source candidate.
-/
namespace AttackOnStokes.Bridges.O3EuclideanWeakTests

open MeasureTheory Set Filter Function Metric
open scoped ENNReal InnerProductSpace ContDiff Topology BigOperators
open D3_QFB.EnergyPath O3EuclideanCurlCore

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {d : ℕ}

def bump (d : ℕ) : ContDiffBump (0 : Vec d) :=
  ⟨1,2,by norm_num,by norm_num⟩

def shrink (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹

private theorem shrink_pos (n : ℕ) : 0<shrink n := by
  unfold shrink
  positivity

private theorem shrink_le (n : ℕ) : shrink n≤1 :=
  inv_le_one_of_one_le₀ (by simp)

def cutoff (d n : ℕ) (x : Vec d) : ℝ :=
  bump d (shrink n • x)

theorem cutoff_smooth (d n : ℕ) : ContDiff ℝ ∞ (cutoff d n) :=
  (bump d).contDiff.comp (contDiff_const.smul contDiff_id)

theorem cutoff_bounds (d n : ℕ) (x : Vec d) :
    0≤cutoff d n x ∧ cutoff d n x≤1 :=
  ⟨(bump d).nonneg,(bump d).le_one⟩

theorem cutoff_compact (d n : ℕ) : HasCompactSupport (cutoff d n) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (x:=(0:Vec d)) (r:=2*((n:ℝ)+1)))
  intro x hx
  by_contra hn
  have H : 2*((n:ℝ)+1)<‖x‖ := by
    simpa only [Metric.mem_closedBall,dist_zero_right,not_le] using hn
  have he : 2≤dist (shrink n • x) (0:Vec d) := by
    rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (shrink_pos n).le]
    unfold shrink
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ (by positivity : 0<(n:ℝ)+1)).mpr H.le
  exact hx ((bump d).zero_of_le_dist he)

/-- A single bound for the coordinate derivatives of every scaled
cutoff. In fact they decay like the inverse expansion radius. -/
theorem cutoff_derivative_bound (d : ℕ) (i : Fin d) :
    ∃ K : ℝ,0≤K ∧ ∀ n x, ‖dx (euclidean d) (cutoff d n) i x‖≤K := by
  let e : Vec d := coordinateVector i
  let g (x : Vec d) := fderiv ℝ (bump d : Vec d → ℝ) x e
  have cg : Continuous g :=
    ((bump d).contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hg : HasCompactSupport g := (bump d).hasCompactSupport.fderiv_apply ℝ e
  obtain ⟨K,hK⟩ := hg.exists_bound_of_continuous cg
  refine ⟨max K 0,le_max_right _ _,?_⟩
  intro n x
  let L : Vec d →L[ℝ] Vec d := shrink n • ContinuousLinearMap.id ℝ _
  have E : cutoff d n=(bump d : Vec d → ℝ) ∘ L := rfl
  rw [dx_eq_fderiv _ (cutoff_smooth d n),E,
    fderiv_comp _ ((bump d).contDiff.differentiable (by simp) _)
      L.differentiableAt]
  simp only [ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply]
  change ‖fderiv ℝ (bump d : Vec d → ℝ) (shrink n • x) (shrink n • e)‖≤max K 0
  rw [map_smul,norm_smul,Real.norm_of_nonneg (shrink_pos n).le]
  change shrink n*‖g (shrink n • x)‖≤max K 0
  exact (mul_le_of_le_one_left (norm_nonneg _) (shrink_le n)).trans
    ((hK _).trans (le_max_left _ _))

/-- At each fixed point the expanding cutoff is eventually equal
to one on an entire neighborhood, so its genuine derivatives vanish. -/
theorem cutoff_eventually_one (d : ℕ) (x : Vec d) :
    ∀ᶠ n in atTop, cutoff d n =ᶠ[𝓝 x] (fun _ => (1:ℝ)) := by
  have lim : Tendsto shrink atTop (𝓝 0) := by
    simpa [shrink,one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  have hl : Tendsto (fun n => shrink n • x) atTop (𝓝 (0:Vec d)) := by
    simpa only [zero_smul] using lim.smul
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x))
  filter_upwards [hl.eventually (Metric.ball_mem_nhds (0:Vec d) (by norm_num : (0:ℝ)<1))]
    with n hn
  exact ((bump d).eventuallyEq_one_of_mem_ball hn).comp_tendsto
    ((continuous_const.smul continuous_id).continuousAt (x:=x))

section Smooth
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A literal smooth finite-energy test, with no compact-support
requirement. Its jets are those of the native translation derivative. -/
structure SmoothH1 (f : Vec d → F) : Prop where
  smooth : ContDiff ℝ ∞ f
  value : MemLp f 2 volume
  gradient : ∀ i,MemLp (dx (euclidean d) f i) 2 volume

theorem smooth_dx {f : Vec d → F} (hf : ContDiff ℝ ∞ f) (i : Fin d) :
    ContDiff ℝ ∞ (dx (euclidean d) f i) := by
  rw [show dx (euclidean d) f i =
    (fun x => fderiv ℝ f x (coordinateVector i)) from funext (dx_eq_fderiv f hf i)]
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem native_test {f : Vec d → F}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    test (euclidean d) f :=
  ⟨hc,fun x => hf.comp (contDiff_const.add contDiff_id)⟩

def cut (n : ℕ) (f : Vec d → F) (x : Vec d) : F :=
  cutoff d n x • f x

theorem cut_smooth (n : ℕ) {f : Vec d → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (cut n f) := (cutoff_smooth d n).smul hf

theorem cut_test (n : ℕ) {f : Vec d → F} (hf : ContDiff ℝ ∞ f) :
    test (euclidean d) (cut n f) :=
  native_test (cut_smooth n hf) ((cutoff_compact d n).smul_right)

theorem cut_dx (n : ℕ) {f : Vec d → F} (hf : ContDiff ℝ ∞ f)
    (i : Fin d) (x : Vec d) :
    dx (euclidean d) (cut n f) i x =
      cutoff d n x • dx (euclidean d) f i x+
        dx (euclidean d) (cutoff d n) i x • f x := by
  let z (r : ℝ) := x+r • coordinateVector i
  have hz : ContDiff ℝ ∞ z := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hc := ((cutoff_smooth d n).comp hz).differentiable (by simp) (0:ℝ)
  have hd := (hf.comp hz).differentiable (by simp) (0:ℝ)
  have H := deriv_fun_smul hc hd
  simpa only [dx,euclidean,cut,Function.comp_def,z,coordinateVector,zero_smul,add_zero] using H

theorem cut_jet_eventually (f : Vec d → F) (hf : ContDiff ℝ ∞ f)
    (i : Fin d) (x : Vec d) :
    ∀ᶠ n in atTop,cut n f x=f x ∧
      dx (euclidean d) (cut n f) i x=dx (euclidean d) f i x := by
  filter_upwards [cutoff_eventually_one d x] with n hn
  have h1 : cutoff d n x=1 := hn.eq_of_nhds
  have h0 : dx (euclidean d) (cutoff d n) i x=0 := by
    rw [dx_eq_fderiv _ (cutoff_smooth d n),hn.fderiv_eq]
    simp
  simp only [cut,h1,one_smul,cut_dx n hf,h0,zero_smul,add_zero]

end Smooth

section Pairings
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem inner_integrable {u f : Vec d → F}
    (hu : MemLp u 2 volume) (hf : MemLp f 2 volume) :
    Integrable (fun x => ⟪u x,f x⟫_ℝ) volume :=
  (hu.norm.integrable_mul hf.norm).mono'
    (hu.aestronglyMeasurable.inner hf.aestronglyMeasurable)
    (.of_forall fun x => norm_inner_le_norm _ _)

private theorem cut_mem (n : ℕ) {f : Vec d → F} (hf : ContDiff ℝ ∞ f) :
    MemLp (cut n f) 2 volume :=
  (cut_smooth n hf).continuous.memLp_of_hasCompactSupport (cut_test n hf).1

private theorem cut_dx_mem (n : ℕ) {f : Vec d → F} (hf : ContDiff ℝ ∞ f)
    (i : Fin d) : MemLp (dx (euclidean d) (cut n f) i) 2 volume := by
  rw [show dx (euclidean d) (cut n f) i =
    fun x => fderiv ℝ (cut n f) x (coordinateVector i) from
      funext (dx_eq_fderiv _ (cut_smooth n hf) i)]
  exact (((cut_smooth n hf).continuous_fderiv (by simp)).clm_apply
    continuous_const).memLp_of_hasCompactSupport
      ((cut_test n hf).1.fderiv_apply ℝ (coordinateVector i))

theorem value_pair_limit (u f : Vec d → F)
    (hu : MemLp u 2 volume) (hf : SmoothH1 f) :
    Tendsto (fun n => ∫ x,⟪u x,cut n f x⟫_ℝ) atTop
      (𝓝 (∫ x,⟪u x,f x⟫_ℝ)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖u x‖*‖f x‖)
    (fun n => (inner_integrable hu (cut_mem n hf.smooth)).aestronglyMeasurable)
    (hu.norm.integrable_mul hf.value.norm)
  · intro n
    exact .of_forall fun x => (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (by
        rw [cut,norm_smul,Real.norm_of_nonneg (cutoff_bounds d n x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_bounds d n x).2)
        (norm_nonneg _))
  · exact .of_forall fun x => by
      apply tendsto_const_nhds.congr'
      filter_upwards [cutoff_eventually_one d x] with n hn
      simp only [cut,hn.eq_of_nhds,one_smul]

theorem derivative_pair_limit (u f : Vec d → F)
    (hu : MemLp u 2 volume) (hf : SmoothH1 f) (i : Fin d) :
    Tendsto (fun n => ∫ x,⟪u x,dx (euclidean d) (cut n f) i x⟫_ℝ) atTop
      (𝓝 (∫ x,⟪u x,dx (euclidean d) f i x⟫_ℝ)) := by
  obtain ⟨K,hK,bound⟩ := cutoff_derivative_bound d i
  let B (x : Vec d) := ‖u x‖*‖dx (euclidean d) f i x‖+K*(‖u x‖*‖f x‖)
  have hi : Integrable B :=
    (hu.norm.integrable_mul (hf.gradient i).norm).add
      ((hu.norm.integrable_mul hf.value.norm).const_mul K)
  apply tendsto_integral_of_dominated_convergence B
    (fun n => (inner_integrable hu (cut_dx_mem n hf.smooth i)).aestronglyMeasurable) hi
  · intro n
    exact .of_forall fun x => by
      have h := norm_add_le
        (cutoff d n x • dx (euclidean d) f i x)
        (dx (euclidean d) (cutoff d n) i x • f x)
      rw [norm_smul,norm_smul,Real.norm_of_nonneg (cutoff_bounds d n x).1] at h
      have H : ‖dx (euclidean d) (cut n f) i x‖≤
          ‖dx (euclidean d) f i x‖+K*‖f x‖ := by
        rw [cut_dx n hf.smooth]
        exact h.trans (add_le_add
          (mul_le_of_le_one_left (norm_nonneg _) (cutoff_bounds d n x).2)
          (mul_le_mul_of_nonneg_right (bound n x) (norm_nonneg _)))
      exact (norm_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left H (norm_nonneg _)).trans_eq (by unfold B; ring))
  · exact .of_forall fun x => by
      apply tendsto_const_nhds.congr'
      filter_upwards [cut_jet_eventually f hf.smooth i x] with n hn
      rw [hn.2]

end Pairings

/-- Weak divergence can be tested against any smooth H¹ scalar.
In particular pressure need not be compactly supported. -/
theorem weakDiv_smooth (u : Vec d → Vec d) (hu : MemLp u 2 volume)
    (div : weakDiv (euclidean d) u) (p : Vec d → ℝ) (hp : SmoothH1 p) :
    (∫ x,∑ i : Fin d,u x i*dx (euclidean d) p i x)=0 := by
  classical
  have coord (i : Fin d) : MemLp (fun x => u x i) 2 volume :=
    hu.continuousLinearMap_comp (EuclideanSpace.proj i)
  have lim (i : Fin d) :
      Tendsto (fun n => ∫ x,u x i*dx (euclidean d) (cut n p) i x) atTop
        (𝓝 (∫ x,u x i*dx (euclidean d) p i x)) := by
    simpa only [Real.inner_apply,mul_comm] using
      derivative_pair_limit (fun x => u x i) p (coord i) hp i
  have finite (n : ℕ) :
      (∑ i : Fin d,∫ x,u x i*dx (euclidean d) (cut n p) i x)=0 := by
    rw [← integral_finsetSum Finset.univ (fun i _ =>
      (coord i).integrable_mul (cut_dx_mem n hp.smooth i))]
    exact div _ (cut_test n hp.smooth)
  have H := tendsto_finsetSum Finset.univ (fun i _ => lim i)
  have hz : Tendsto (fun n => ∑ i : Fin d,∫ x,u x i*
      dx (euclidean d) (cut n p) i x) atTop (𝓝 0) :=
    tendsto_const_nhds.congr (fun n => (finite n).symm)
  rw [integral_finsetSum Finset.univ (fun i _ =>
    (coord i).integrable_mul (hp.gradient i))]
  exact tendsto_nhds_unique H hz

/-- The literal original weak gradient can be paired with smooth
H¹ vector tests. There is no boundary term at spatial infinity. -/
theorem weakGradient_smooth (u : Vec d → Vec d) (g : Fin d → Vec d → Vec d)
    (hu : MemLp u 2 volume) (hg : ∀ i,MemLp (g i) 2 volume)
    (weak : weakGradient (euclidean d) u g) (i : Fin d)
    (f : Vec d → Vec d) (hf : SmoothH1 f) :
    (∫ x,⟪g i x,f x⟫_ℝ)=-(∫ x,⟪u x,dx (euclidean d) f i x⟫_ℝ) := by
  have H := value_pair_limit (g i) f (hg i) hf
  have J := (derivative_pair_limit u f hu hf i).neg
  have E : (fun n => ∫ x,⟪g i x,cut n f x⟫_ℝ)=
      (fun n => -(∫ x,⟪u x,dx (euclidean d) (cut n f) i x⟫_ℝ)) :=
    funext fun n => weak i _ (cut_test n hf.smooth)
  rw [E] at H
  exact tendsto_nhds_unique H J

#check @cutoff_derivative_bound
#check @weakDiv_smooth
#check @weakGradient_smooth
end
end AttackOnStokes.Bridges.O3EuclideanWeakTests
