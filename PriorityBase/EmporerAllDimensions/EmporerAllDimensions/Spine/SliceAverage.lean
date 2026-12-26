import EmporerAllDimensions.Spine.SlicePrimitive
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
Scalar slicing of Schwartz functions. Work in a product with the maximum norm
to bound the integral over the first coordinate, then transport back to the
native Euclidean coordinates. A fixed normalized bump extends functions in
the opposite direction.
-/
set_option autoImplicit false
noncomputable section

namespace EmporerAllDimensions.SliceAverage

open AttackOnStokes.Bridges.DomainFrechetIsomorphism
open ModifiedNSE.Euclidean SchwartzCurl SchwartzSplit SlicePrimitive
open MeasureTheory Filter
open scoped SchwartzMap BigOperators ContDiff

variable {d : ℕ}

private def chartLinear (d : ℕ) : (ℝ × V d) ≃ₗ[ℝ] V (d+1) where
  toFun p := WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) p.1 (fun i : Fin d => p.2 i))
  invFun x := (x 0, WithLp.toLp 2 (fun i : Fin d => x i.succ))
  left_inv p := by
    refine Prod.ext rfl ?_
    apply PiLp.ext
    intro i
    simp only [PiLp.toLp_apply, Fin.cons_succ]
  right_inv x := by
    apply PiLp.ext
    intro i
    refine Fin.cases rfl (fun j => ?_) i
    simp only [PiLp.toLp_apply, Fin.cons_succ]
  map_add' p q := by
    apply PiLp.ext
    intro i
    refine Fin.cases rfl (fun j => ?_) i
    simp only [PiLp.toLp_apply, PiLp.add_apply, Fin.cons_succ] <;> rfl
  map_smul' a p := by
    apply PiLp.ext
    intro i
    refine Fin.cases rfl (fun j => ?_) i
    simp only [PiLp.toLp_apply, PiLp.smul_apply, Fin.cons_succ, RingHom.id_apply] <;> rfl

def chart (d : ℕ) : (ℝ × V d) ≃L[ℝ] V (d+1) := (chartLinear d).toContinuousLinearEquiv

theorem chart_zero (p : ℝ × V d) : chart d p 0 = p.1 := rfl

theorem chart_succ (p : ℝ × V d) (i : Fin d) : chart d p i.succ = p.2 i := by
  change Fin.cons (α := fun _ => ℝ) p.1 (fun j : Fin d => p.2 j) i.succ = _
  rw [Fin.cons_succ]

theorem chart_axis (d : ℕ) : chart d (1,0) = basis (0 : Fin (d+1)) := by
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [chart_zero]
    simp [basis, EuclideanSpace.single]
  · rw [chart_succ]
    simp [basis, EuclideanSpace.single, PiLp.single_apply]

theorem chart_tail (i : Fin d) : chart d (0,basis i) = basis i.succ := by
  apply PiLp.ext
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · rw [chart_zero]
    simp [basis, EuclideanSpace.single, PiLp.single_apply]
  · rw [chart_succ]
    simp [basis, EuclideanSpace.single, PiLp.single_apply]

private theorem pull_norm {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1)
    {f : F → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ n f (L x)‖ := by
  rw [L.iteratedFDeriv_comp_right hf x (i := n) (mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)

private def bump : ContDiffBump (0 : ℝ) := ⟨1,2,zero_lt_one,one_lt_two⟩

private def rho : 𝓢(ℝ,ℝ) :=
  (bump.hasCompactSupport_normed (μ := volume)).toSchwartzMap bump.contDiff_normed

private theorem rho_mass : ∫ t : ℝ, rho t = 1 :=
  bump.integral_normed (μ := volume)

/-- Tensor with a scalar Schwartz function, including control of all
polynomially weighted mixed derivatives in the product norm. -/
def tensor (d : ℕ) (g : 𝓢(ℝ,ℝ)) : Scalar d →L[ℝ] 𝓢(ℝ × V d, ℝ) := by
  let L := ContinuousLinearMap.fst ℝ ℝ (V d)
  let R := ContinuousLinearMap.snd ℝ ℝ (V d)
  refine SchwartzMap.mkCLM (σ := RingHom.id ℝ)
    (fun (f : Scalar d) (p : ℝ × V d) => g (L p) * f (R p))
    (fun f h p => mul_add (g (L p)) (f (R p)) (h (R p)))
    (fun a f p => mul_left_comm (g (L p)) a (f (R p)))
    (fun f => ((g.smooth ⊤).comp L.contDiff).mul ((f.smooth ⊤).comp R.contDiff)) ?_
  rintro ⟨k,n⟩
  let s := Finset.Iic (k,n)
  let A := s.sup (schwartzSeminormFamily ℝ ℝ ℝ) g
  have hA : 0 ≤ A := apply_nonneg _ _
  refine ⟨s, (∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)) * (2^k * A) * 2^k,
    by positivity, ?_⟩
  intro f p
  let B := s.sup (schwartzSeminormFamily ℝ (V d) ℝ) f
  have hw : ‖p‖ ≤ (1 + ‖L p‖) * (1 + ‖R p‖) := by
    change max ‖p.1‖ ‖p.2‖ ≤ (1 + ‖p.1‖) * (1 + ‖p.2‖)
    rw [add_mul, one_mul, mul_add, mul_one]
    exact max_le (by linarith [norm_nonneg p.2, mul_nonneg (norm_nonneg p.1) (norm_nonneg p.2)])
      (by linarith [norm_nonneg p.1, mul_nonneg (norm_nonneg p.1) (norm_nonneg p.2)])
  have hmul := norm_iteratedFDeriv_mul_le ((g.smooth ⊤).comp L.contDiff)
    ((f.smooth ⊤).comp R.contDiff) p (n := n) (mod_cast le_top)
  refine (mul_le_mul_of_nonneg_left hmul (pow_nonneg (norm_nonneg p) k)).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Finset.mem_range_succ_iff.mp hi
  have hg : (1 + ‖L p‖)^k * ‖iteratedFDeriv ℝ i (g ∘ L) p‖ ≤ 2^k * A := by
    refine (mul_le_mul_of_nonneg_left
      (pull_norm L (ContinuousLinearMap.norm_fst_le _ _ _) (g.smooth ⊤) i p)
      (by positivity)).trans ?_
    exact SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k,n)) le_rfl hi' g (L p)
  have hf : (1 + ‖R p‖)^k * ‖iteratedFDeriv ℝ (n-i) (f ∘ R) p‖ ≤ 2^k * B := by
    refine (mul_le_mul_of_nonneg_left
      (pull_norm R (ContinuousLinearMap.norm_snd_le _ _ _) (f.smooth ⊤) (n-i) p)
      (by positivity)).trans ?_
    exact SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k,n))
      le_rfl (Nat.sub_le n i) f (R p)
  calc
    _ ≤ ((1 + ‖L p‖) * (1 + ‖R p‖))^k *
        ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (g ∘ L) p‖ *
          ‖iteratedFDeriv ℝ (n-i) (f ∘ R) p‖) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw k) (by positivity)
    _ = (n.choose i : ℝ) * (((1 + ‖L p‖)^k * ‖iteratedFDeriv ℝ i (g ∘ L) p‖) *
        ((1 + ‖R p‖)^k * ‖iteratedFDeriv ℝ (n-i) (f ∘ R) p‖)) := by rw [mul_pow]; ring
    _ ≤ (n.choose i : ℝ) * ((2^k * A) * (2^k * B)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hg hf (by positivity) (by positivity)) (by positivity)
    _ = (n.choose i : ℝ) * (2^k * A) * 2^k * B := by ring

def extend (d : ℕ) : Scalar d →L[ℝ] Scalar (d+1) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (chart d).symm).comp (tensor d rho)

theorem extend_chart (f : Scalar d) (t : ℝ) (x : V d) :
    extend d f (chart d (t,x)) = rho t * f x := by
  change tensor d rho f ((chart d).symm (chart d (t,x))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl

private def incl (d : ℕ) : V d →L[ℝ] (ℝ × V d) := ContinuousLinearMap.inr ℝ ℝ (V d)

private theorem incl_norm (x : V d) : ‖incl d x‖ = ‖x‖ := by
  change max ‖(0:ℝ)‖ ‖x‖ = _
  rw [norm_zero, max_eq_right (norm_nonneg x)]

private theorem incl_bound (d : ℕ) : ‖incl d‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [incl_norm, one_mul]

private def v (d : ℕ) : ℝ × V d := (1,0)

private theorem v_norm (d : ℕ) : ‖v d‖ = 1 := by
  simp [v, Prod.norm_def]

private theorem incl_shift (t : ℝ) (x : V d) : incl d x + t • v d = (t,x) := by
  apply Prod.ext
  · change (0:ℝ) + t * 1 = t
    rw [zero_add, mul_one]
  · change x + t • (0:V d) = x
    rw [smul_zero, add_zero]

private def marginal (d : ℕ) : 𝓢(ℝ × V d, ℝ) →L[ℝ] Scalar d := by
  refine SchwartzMap.mkCLM (σ := RingHom.id ℝ)
    (fun (f : 𝓢(ℝ × V d, ℝ)) => line Set.univ (v d) f ∘ incl d)
    ?_ ?_ ?_ ?_
  · intro f g x
    simp only [Function.comp_apply, line, setIntegral_univ, add_apply]
    exact integral_add (integrable_line _ (v_norm d) f (incl d x))
      (integrable_line _ (v_norm d) g (incl d x))
  · intro a f x
    simp only [Function.comp_apply, line, setIntegral_univ, smul_apply,
      RingHom.id_apply, smul_eq_mul, integral_const_mul]
  · intro f
    exact (line_smooth Set.univ _ (v_norm d) f).comp (incl d).contDiff
  · rintro ⟨k,n⟩
    obtain ⟨s,C,hC,h⟩ := line_bound (F := ℝ) Set.univ MeasurableSet.univ
      (v d) (v_norm d) k n
    refine ⟨s,C,hC,fun f x => ?_⟩
    have hh := h f (incl d x) (fun t _ => by
      rw [incl_norm, incl_shift, Prod.norm_def]
      exact le_max_right _ _)
    rw [incl_norm] at hh
    exact (mul_le_mul_of_nonneg_left (pull_norm (incl d) (incl_bound d)
      (line_smooth Set.univ (v d) (v_norm d) f) n x) (pow_nonneg (norm_nonneg x) k)).trans hh

/-- Fiber integral in the first native Euclidean coordinate. -/
def avg (d : ℕ) : Scalar (d+1) →L[ℝ] Scalar d :=
  (marginal d).comp (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (chart d))

theorem avg_apply (f : Scalar (d+1)) (x : V d) :
    avg d f x = ∫ t : ℝ, f (chart d (t,x)) := by
  change (∫ t : ℝ in Set.univ, f (chart d (incl d x + t • v d))) = _
  simp only [setIntegral_univ, incl_shift]

theorem avg_extend (d : ℕ) (f : Scalar d) : avg d (extend d f) = f := by
  apply DFunLike.ext
  intro x
  rw [avg_apply]
  simp only [extend_chart, integral_mul_const, rho_mass, one_mul]

private def base (d : ℕ) : V d →L[ℝ] V (d+1) :=
  (chart d).toContinuousLinearMap.comp (incl d)

private theorem base_axis (i : Fin d) : base d (basis i) = basis i.succ :=
  chart_tail i

private theorem base_shift (t : ℝ) (x : V d) :
    base d x + t • basis (0 : Fin (d+1)) = chart d (t,x) := by
  rw [← chart_axis]
  change chart d (incl d x) + t • chart d (v d) = _
  rw [← map_smul, ← map_add, incl_shift]

private theorem axis_norm (d : ℕ) : ‖basis (0 : Fin (d+1))‖ = 1 := by
  simp [basis, EuclideanSpace.single]

private theorem avg_line (f : Scalar (d+1)) (x : V d) :
    avg d f x = line Set.univ (basis 0) f (base d x) := by
  rw [avg_apply, line, setIntegral_univ]
  simp only [base_shift]

private theorem line_shift (f : Scalar (d+1)) (x : V (d+1)) (s : ℝ) :
    line Set.univ (basis 0) f (x + s • basis 0) = line Set.univ (basis 0) f x := by
  simp only [line, setIntegral_univ, add_assoc, ← add_smul]
  exact integral_add_left_eq_self (fun t : ℝ => f (x + t • basis 0)) s

theorem line_zero (d : ℕ) (f : Scalar (d+1)) (h : avg d f = 0) (x : V (d+1)) :
    (∫ t : ℝ, f (x + t • basis (0 : Fin (d+1)))) = 0 := by
  obtain ⟨⟨t,y⟩, rfl⟩ := (chart d).surjective x
  have he := line_shift f (base d y) t
  rw [base_shift, ← avg_line, h] at he
  simpa only [line, setIntegral_univ, zero_apply] using he

private theorem line_direction (f : Scalar (d+1)) (x : V (d+1)) (j : Fin (d+1)) :
    line Set.univ (basis 0) (direction j f) x =
      line Set.univ (basis 0) (SchwartzMap.fderivCLM ℝ _ ℝ f) x (basis j) := by
  simp only [line, setIntegral_univ]
  exact (ContinuousLinearMap.integral_apply
    (integrable_line _ (axis_norm d) (SchwartzMap.fderivCLM ℝ _ ℝ f) x) (basis j)).symm

theorem avg_zero (d : ℕ) (f : Scalar (d+1)) : avg d (direction 0 f) = 0 := by
  apply DFunLike.ext
  intro y
  rw [avg_line, line, setIntegral_univ]
  exact line_direction_zero 0 f (base d y)

theorem avg_succ (d : ℕ) (i : Fin d) (f : Scalar (d+1)) :
    avg d (direction i.succ f) = direction i (avg d f) := by
  apply DFunLike.ext
  intro x
  rw [avg_line, line_direction, direction_apply]
  have h := (line_hasFDerivAt Set.univ _ (axis_norm d) f (base d x)).comp x
    (base d).hasFDerivAt
  have he : (avg d f : V d → ℝ) = line Set.univ (basis 0) f ∘ base d :=
    funext (avg_line f)
  rw [he, h.fderiv, ContinuousLinearMap.comp_apply, base_axis]

theorem extend_succ (d : ℕ) (i : Fin d) (f : Scalar d) :
    direction i.succ (extend d f) = extend d (direction i f) := by
  apply DFunLike.ext
  intro p
  obtain ⟨⟨t,x⟩, rfl⟩ := (chart d).surjective p
  rw [direction_apply, extend_chart, direction_apply]
  have hpath : HasFDerivAt (fun y : V d => chart d (t,y)) (base d) x := by
    have he : (fun y : V d => chart d (t,y)) =
        (fun y => base d y + t • basis (0 : Fin (d+1))) :=
      funext fun y => (base_shift t y).symm
    rw [he]
    exact (base d).hasFDerivAt.add_const _
  have h := ((extend d f).hasFDerivAt (chart d (t,x))).comp x hpath
  have he : (extend d f : V (d+1) → ℝ) ∘ (fun y : V d => chart d (t,y)) =
      (fun y => rho t * f y) := funext (extend_chart f t)
  rw [he] at h
  have hd := h.unique ((f.hasFDerivAt x).const_mul (rho t))
  have hi := congrArg (fun L : V d →L[ℝ] ℝ => L (basis i)) hd
  simpa only [ContinuousLinearMap.comp_apply, base_axis, smul_apply, smul_eq_mul] using hi

/-- The normalized extension and the whole-line average supply the scalar
splitting used by the solenoidal dimension recursion. -/
def slice (d : ℕ) : Slice d :=
  SlicePrimitive.of_average (avg d) (extend d) (line_zero d) (avg_extend d)
    (avg_zero d) (avg_succ d) (extend_succ d)

end EmporerAllDimensions.SliceAverage
end
