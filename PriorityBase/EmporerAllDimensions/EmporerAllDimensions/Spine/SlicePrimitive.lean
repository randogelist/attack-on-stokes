import EmporerAllDimensions.Spine.SchwartzSplit
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Scalar line integrals and Schwartz primitives. Differentiation commutes with
integration over every fixed part of the line. On the half-line directed
away from the origin each polynomial seminorm is controlled by an input
seminorm bound with two extra powers. For a function of zero line integral
the two outward primitives agree, so no cutoff is needed.
-/

set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.SlicePrimitive

open AttackOnStokes.Bridges.DomainFrechetIsomorphism
open ModifiedNSE.Euclidean SchwartzCurl SchwartzSplit
open Set Filter MeasureTheory
open scoped SchwartzMap BigOperators ContDiff Topology RealInnerProductSpace

section Line
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def line (S : Set ℝ) (v : E) (f : 𝓢(E,F)) (x : E) : F :=
  ∫ t : ℝ in S, f (x + t • v)

private def decay (t : ℝ) : ℝ := ((1 + ‖t‖) ^ 2)⁻¹

private theorem decay_int : Integrable decay := by
  have h : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-(2 : ℝ))) :=
    integrable_one_add_norm (by norm_num)
  have he : decay = fun t : ℝ => (1 + ‖t‖) ^ (-(2 : ℝ)) := by
    funext t
    rw [decay, Real.rpow_neg (by positivity), Real.rpow_two]
  rw [he]
  exact h

private theorem triangle (v : E) (hv : ‖v‖ = 1) (x : E) (t : ℝ) :
    ‖t‖ ≤ ‖x + t • v‖ + ‖x‖ := by
  simpa only [add_sub_cancel_left, norm_smul, hv, mul_one] using
    norm_sub_le (x + t • v) x

private theorem weighted (v : E) (f : 𝓢(E,F)) (k n : ℕ) (x : E) (t R : ℝ)
    (hx : ‖x‖ ^ k ≤ (1 + ‖x + t • v‖) ^ k)
    (ht : 1 + ‖t‖ ≤ R * (1 + ‖x + t • v‖)) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f (x + t • v)‖ ≤
      decay t * (R ^ 2 * (2 ^ (k+2) *
        (Finset.Iic (k+2,n)).sup (schwartzSeminormFamily ℝ E F) f)) := by
  let y := x + t • v
  have hs := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
    (m := (k+2,n)) (k := k+2) (n := n) le_rfl le_rfl f y
  rw [decay, le_inv_mul_iff₀ (by positivity)]
  calc
    _ ≤ (R * (1 + ‖y‖)) ^ 2 * ((1 + ‖y‖) ^ k * ‖iteratedFDeriv ℝ n f y‖) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) ht 2)
        (mul_le_mul_of_nonneg_right hx (norm_nonneg _)) (by positivity) (sq_nonneg _)
    _ = R ^ 2 * ((1 + ‖y‖) ^ (k+2) * ‖iteratedFDeriv ℝ n f y‖) := by
      rw [pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (sq_nonneg R)

private theorem local_bound (v : E) (hv : ‖v‖ = 1) (f : 𝓢(E,F)) (R : ℝ) :
    ∃ B : ℝ → ℝ, Integrable B ∧ ∀ t : ℝ, ∀ x : E, ‖x‖ ≤ R → ‖f (x + t • v)‖ ≤ B t := by
  refine ⟨_, decay_int.mul_const ((1+R) ^ 2 * ((2 : ℝ) ^ (0+2 : ℕ) *
    (Finset.Iic (0+2,0)).sup (schwartzSeminormFamily ℝ E F) f)), ?_⟩
  intro t x hx
  have ht : 1 + ‖t‖ ≤ (1+R) * (1 + ‖x + t • v‖) := by
    have hr : 0 ≤ R := (norm_nonneg _).trans hx
    nlinarith [triangle v hv x t, mul_nonneg hr (norm_nonneg (x + t • v))]
  simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using
    weighted v f 0 0 x t (1+R) (by simp) ht

theorem integrable_line (v : E) (hv : ‖v‖ = 1) (f : 𝓢(E,F)) (x : E) :
    Integrable (fun t : ℝ => f (x + t • v)) := by
  obtain ⟨B,hB,h⟩ := local_bound v hv f ‖x‖
  have hc : Continuous (fun t : ℝ => f (x + t • v)) :=
    f.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  exact hB.mono' hc.aestronglyMeasurable (Eventually.of_forall fun t => h t x le_rfl)

variable [CompleteSpace F]

theorem line_hasFDerivAt (S : Set ℝ) (v : E) (hv : ‖v‖ = 1) (f : 𝓢(E,F)) (x : E) :
    HasFDerivAt (line S v f) (line S v (SchwartzMap.fderivCLM ℝ E F f) x) x := by
  let g := SchwartzMap.fderivCLM ℝ E F f
  obtain ⟨B,hB,h⟩ := local_bound v hv g (‖x‖+1)
  have hs : {y : E | ‖y‖ ≤ ‖x‖ + 1} ∈ 𝓝 x :=
    (continuous_norm.continuousAt.eventually (ge_mem_nhds (by linarith : ‖x‖ < ‖x‖ + 1)))
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume.restrict S) (𝕜 := ℝ)
    (F := fun y t => f (y + t • v)) (F' := fun y t => g (y + t • v))
    (bound := B) hs (Eventually.of_forall fun y =>
      (integrable_line v hv f y).restrict.aestronglyMeasurable)
    (integrable_line v hv f x).restrict (integrable_line v hv g x).restrict.aestronglyMeasurable
    (Eventually.of_forall fun t y hy => h t y hy) hB.restrict ?_
  refine Eventually.of_forall fun t y _ => ?_
  have hshift : HasFDerivAt (fun z : E => z + t • v) (ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id (𝕜 := ℝ) y).add_const _
  simpa only [Function.comp_def, ContinuousLinearMap.comp_id, g, SchwartzMap.fderivCLM_apply] using
    (f.hasFDerivAt (y + t • v)).comp y hshift

theorem line_smooth (S : Set ℝ) (v : E) (hv : ‖v‖ = 1) (f : 𝓢(E,F)) :
    ContDiff ℝ ∞ (line S v f) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing F with
  | zero =>
    have h : Differentiable ℝ (line S v f) :=
      fun x => (line_hasFDerivAt S v hv f x).differentiableAt
    simpa using h.continuous
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (line_hasFDerivAt S v hv f x).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (line S v f) = line S v (SchwartzMap.fderivCLM ℝ E F f)
      from funext fun x => (line_hasFDerivAt S v hv f x).fderiv]
    exact ih (SchwartzMap.fderivCLM ℝ E F f)

private theorem line_norm (S : Set ℝ) (v : E) (hv : ‖v‖ = 1) (n : ℕ) (f : 𝓢(E,F)) (x : E) :
    ‖iteratedFDeriv ℝ n (line S v f) x‖ ≤ ∫ t : ℝ in S, ‖iteratedFDeriv ℝ n f (x + t • v)‖ := by
  induction n generalizing F with
  | zero =>
    simp only [norm_iteratedFDeriv_zero]
    exact norm_integral_le_integral_norm _
  | succ n ih =>
    rw [← norm_iteratedFDeriv_fderiv,
      show fderiv ℝ (line S v f) = line S v (SchwartzMap.fderivCLM ℝ E F f)
        from funext fun y => (line_hasFDerivAt S v hv f y).fderiv]
    have h := ih (SchwartzMap.fderivCLM ℝ E F f)
    change ‖iteratedFDeriv ℝ n (line S v (SchwartzMap.fderivCLM ℝ E F f)) x‖ ≤
      ∫ t : ℝ in S, ‖iteratedFDeriv ℝ n (fderiv ℝ f) (x + t • v)‖ at h
    simpa only [norm_iteratedFDeriv_fderiv] using h

theorem line_bound (S : Set ℝ) (hS : MeasurableSet S) (v : E) (hv : ‖v‖ = 1) (k n : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧ ∀ (f : 𝓢(E,F)) (x : E),
      (∀ t ∈ S, ‖x‖ ≤ ‖x + t • v‖) →
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (line S v f) x‖ ≤
        C * s.sup (schwartzSeminormFamily ℝ E F) f := by
  let I := ∫ t : ℝ in S, decay t
  have hI : 0 ≤ I := integral_nonneg (fun _ => by unfold decay; positivity)
  refine ⟨Finset.Iic (k+2,n), I * (2 ^ 2 * 2 ^ (k+2)), by positivity, ?_⟩
  intro f x hx
  let M := (Finset.Iic (k+2,n)).sup (schwartzSeminormFamily ℝ E F) f
  refine (mul_le_mul_of_nonneg_left (line_norm S v hv n f x) (by positivity : 0 ≤ ‖x‖ ^ k)).trans ?_
  rw [← integral_const_mul]
  calc
    _ ≤ ∫ t : ℝ in S, decay t * (2 ^ 2 * (2 ^ (k+2) * M)) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity)
        ((decay_int.mul_const _).restrict) ?_
      filter_upwards [ae_restrict_mem hS] with t ht
      have hy : ‖x‖ ≤ 1 + ‖x + t • v‖ := by linarith [hx t ht]
      exact weighted v f k n x t 2 (pow_le_pow_left₀ (norm_nonneg _) hy _)
        (by linarith [triangle v hv x t, hx t ht])
    _ = _ := by
      rw [integral_mul_const]
      change I * (2 ^ 2 * (2 ^ (k+2) * M)) = (I * (2 ^ 2 * 2 ^ (k+2))) * M
      ring

end Line

section Primitive

open Bornology
variable {d : ℕ}

private theorem unit_axis (j : Fin d) : ‖basis j‖ = 1 := by
  simp [basis, EuclideanSpace.single]

private theorem path_deriv (j : Fin d) (f : Scalar d) (x : V d) (t : ℝ) :
    HasDerivAt (fun r : ℝ => f (x + r • basis j)) (direction j f (x + t • basis j)) t := by
  have hp : HasDerivAt (fun r : ℝ => x + r • basis j) (basis j) t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (basis j)).const_add x)
  exact (f.hasFDerivAt (x + t • basis j)).comp_hasDerivAt t hp

private theorem path_limits (j : Fin d) (f : Scalar d) (x : V d) :
    Tendsto (fun r : ℝ => f (x + r • basis j)) atBot (𝓝 0) ∧
    Tendsto (fun r : ℝ => f (x + r • basis j)) atTop (𝓝 0) := by
  have h (l : Filter ℝ) (hl : Tendsto (fun r : ℝ => |r|) l atTop) :
      Tendsto (fun r : ℝ => f (x + r • basis j)) l (𝓝 0) := by
    have hu : Tendsto (fun r : ℝ => x + r • basis j) l (cocompact (V d)) := by
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_atTop.2 fun a => ?_
      filter_upwards [hl.eventually (eventually_ge_atTop (a + ‖x‖))] with r hr
      have ht := triangle (basis j) (unit_axis j) x r
      rw [Real.norm_eq_abs] at ht
      change a + ‖x‖ ≤ |r| at hr
      change a ≤ ‖x + r • basis j‖
      linarith
    exact f.tendsto_cocompact.comp hu
  constructor
  · apply h
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [eventually_le_atBot (-a)] with r hr
    exact le_trans (by linarith : a ≤ -r) (neg_le_abs r)
  · apply h
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [eventually_ge_atTop a] with r hr using hr.trans (le_abs_self r)

theorem line_direction_zero (j : Fin d) (f : Scalar d) (x : V d) :
    (∫ t : ℝ, direction j f (x + t • basis j)) = 0 := by
  obtain ⟨hl,hr⟩ := path_limits j f x
  exact (integral_of_hasDerivAt_of_tendsto (path_deriv j f x)
    (integrable_line _ (unit_axis j) (direction j f) x) hl hr).trans (sub_zero _)

theorem line_primitive (j : Fin d) (f : Scalar d) (x : V d) :
    fderiv ℝ (line (Iic 0) (basis j) f) x (basis j) = f x := by
  rw [(line_hasFDerivAt (Iic 0) (basis j) (unit_axis j) f x).fderiv]
  let g := SchwartzMap.fderivCLM ℝ (V d) ℝ f
  have hi : IntegrableOn (fun t : ℝ => g (x + t • basis j)) (Iic 0) :=
    (integrable_line _ (unit_axis j) g x).integrableOn
  refine (ContinuousLinearMap.integral_apply hi (basis j)).trans ?_
  have h := integral_Iic_of_hasDerivAt_of_tendsto' (a := 0)
    (fun t _ => path_deriv j f x t)
    (integrable_line _ (unit_axis j) (direction j f) x).integrableOn (path_limits j f x).1
  change (∫ t : ℝ in Iic 0, direction j f (x + t • basis j)) = f x
  simpa only [zero_smul, add_zero, sub_zero] using h

private theorem outward (j : Fin d) (x : V d) (t : ℝ)
    (h : 0 ≤ t * ⟪x, basis j⟫) : ‖x‖ ≤ ‖x + t • basis j‖ := by
  have hs : ‖x‖ ^ 2 ≤ ‖x + t • basis j‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right]
    linarith [sq_nonneg ‖t • basis j‖]
  nlinarith [norm_nonneg (x + t • basis j)]

private theorem tails_eq (j : Fin d) (f : Scalar d)
    (hf : ∀ x : V d, (∫ t : ℝ, f (x + t • basis j)) = 0) :
    line (Iic 0) (basis j) f = -line (Ioi 0) (basis j) f := by
  funext x
  change line (Iic 0) (basis j) f x = -line (Ioi 0) (basis j) f x
  rw [← add_eq_zero_iff_eq_neg]
  have h := (integral_add_compl (show MeasurableSet (Iic (0 : ℝ)) from measurableSet_Iic)
    (integrable_line _ (unit_axis j) f x)).trans (hf x)
  rw [compl_Iic] at h
  exact h

private theorem primitive_bound (j : Fin d) (k n : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧ ∀ f : Scalar d,
      (∀ x : V d, (∫ t : ℝ, f (x + t • basis j)) = 0) → ∀ x : V d,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (line (Iic 0) (basis j) f) x‖ ≤
        C * s.sup (schwartzSeminormFamily ℝ (V d) ℝ) f := by
  obtain ⟨s,C,hC,h⟩ := line_bound (F := ℝ) (Iic 0) measurableSet_Iic _ (unit_axis j) k n
  obtain ⟨r,D,hD,g⟩ := line_bound (F := ℝ) (Ioi 0) measurableSet_Ioi _ (unit_axis j) k n
  let p := schwartzSeminormFamily ℝ (V d) ℝ
  refine ⟨s ∪ r, max C D, le_trans hC (le_max_left _ _), ?_⟩
  intro f hf x
  rcases le_total ⟪x, basis j⟫ 0 with hn | hp
  · have hl : s.sup p ≤ (s ∪ r).sup p :=
      Finset.sup_mono (fun _ hi => Finset.mem_union.mpr (Or.inl hi))
    exact (h f x fun t ht => outward j x t (mul_nonneg_of_nonpos_of_nonpos ht hn)).trans
      (mul_le_mul (le_max_left C D) (hl f) (apply_nonneg _ _) (hC.trans (le_max_left C D)))
  · rw [tails_eq j f hf, iteratedFDeriv_neg_apply, norm_neg]
    have hr : r.sup p ≤ (s ∪ r).sup p :=
      Finset.sup_mono (fun _ hi => Finset.mem_union.mpr (Or.inr hi))
    exact (g f x fun t ht => outward j x t (mul_nonneg (le_of_lt ht) hp)).trans
      (mul_le_mul (le_max_right C D) (hr f) (apply_nonneg _ _) (hD.trans (le_max_right C D)))

/-- The antiderivative of a continuous family of zero-integral inputs is a
continuous linear Schwartz family. No continuity of an inverse is assumed. -/
def primitive (j : Fin d) (P : Scalar d →L[ℝ] Scalar d)
    (hP : ∀ f (x : V d), (∫ t : ℝ, P f (x + t • basis j)) = 0) :
    Scalar d →L[ℝ] Scalar d := by
  refine SchwartzMap.mkCLM (σ := RingHom.id ℝ) (fun f => line (Iic 0) (basis j) (P f))
    ?_ ?_ (fun f => line_smooth _ _ (unit_axis j) (P f)) ?_
  · intro f g x
    rw [map_add]
    exact integral_add (μ := volume.restrict (Iic (0 : ℝ)))
      (integrable_line _ (unit_axis j) (P f) x).restrict
      (integrable_line _ (unit_axis j) (P g) x).restrict
  · intro a f x
    rw [map_smul]
    exact integral_smul (μ := volume.restrict (Iic (0 : ℝ)))
      a (fun t : ℝ => P f (x + t • basis j))
  · rintro ⟨k,n⟩
    obtain ⟨s,C,hC,h⟩ := primitive_bound j k n
    let p := schwartzSeminormFamily ℝ (V d) ℝ
    have hp := schwartz_withSeminorms ℝ (V d) ℝ
    have hs := Seminorm.continuous_finsetSup (s := s) (p := p)
      (fun i _ => hp.continuous_seminorm i)
    obtain ⟨r,B,_,hb⟩ := Seminorm.bound_of_continuous hp ((s.sup p).comp P.toLinearMap)
      (hs.comp P.continuous)
    refine ⟨r, C * (B : ℝ), mul_nonneg hC B.coe_nonneg, ?_⟩
    intro f x
    have hb' : (s.sup p) (P f) ≤ (B : ℝ) * (r.sup p) f := hb f
    rw [mul_assoc]
    exact (h (P f) (hP f) x).trans (mul_le_mul_of_nonneg_left hb' hC)

theorem direction_primitive (j : Fin d) (P : Scalar d →L[ℝ] Scalar d)
    (hP : ∀ f (x : V d), (∫ t : ℝ, P f (x + t • basis j)) = 0) (f : Scalar d) :
    direction j (primitive j P hP f) = P f := by
  apply DFunLike.ext
  intro x
  exact line_primitive j (P f) x

/-- Construction of a full slice from a normalized section of the scalar
fiber integral and its transverse derivative identities. -/
def of_average (avg : Scalar (d+1) →L[ℝ] Scalar d)
    (ext : Scalar d →L[ℝ] Scalar (d+1))
    (havg : ∀ f, avg f = 0 → ∀ x : V (d+1),
      (∫ t : ℝ, f (x + t • basis (0 : Fin (d+1)))) = 0)
    (he : ∀ f, avg (ext f) = f) (hz : ∀ f, avg (direction 0 f) = 0)
    (ha : ∀ (i : Fin d) f, avg (direction i.succ f) = direction i (avg f))
    (hx : ∀ (i : Fin d) f, direction i.succ (ext f) = ext (direction i f)) :
    Slice d := by
  let P : Scalar (d+1) →L[ℝ] Scalar (d+1) :=
    ContinuousLinearMap.id ℝ _ - ext.comp avg
  have hP : ∀ f (x : V (d+1)), (∫ t : ℝ, P f (x + t • basis (0 : Fin (d+1)))) = 0 := by
    intro f
    apply havg
    change avg (f - ext (avg f)) = 0
    rw [map_sub, he, sub_self]
  refine ⟨avg, ext, primitive 0 P hP, he, hz, ha, hx, ?_⟩
  intro f
  rw [direction_primitive]
  change ext (avg f) + (f - ext (avg f)) = f
  exact (add_comm (ext (avg f)) (f - ext (avg f))).trans (sub_add_cancel _ _)

end Primitive
end EmporerAllDimensions.SlicePrimitive
end
