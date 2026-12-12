import OddZeta.Uniform10r3.Spine.Pearson

/-! The derivative boundary at M+1 and the differentiated Pearson identity. -/
noncomputable section
namespace UniformOddZeta
open Filter Topology

theorem smooth_D (b n : ℕ) : ContDiff ℝ n (D b) := by
  induction b with
  | zero =>
    rw [show D 0 = (fun x : ℝ => x) by ext x; simp [D]]
    fun_prop
  | succ b ih =>
    rw [show D (b+1) = fun x : ℝ => D b x *
      ((x - (↑(b+1) : ℝ)) * (x + (↑(b+1) : ℝ))) from funext (D_succ b)]
    fun_prop

theorem smooth_G (r t n : ℕ) (x : ℝ) (hx : (M t : ℝ) < x) :
    ContDiffAt ℝ n (pearsonG r t) x := by
  have ha : (poleEnd t : ℝ) ≤ (M t : ℝ) := by
    exact_mod_cast (show poleEnd t ≤ M t by unfold M poleEnd; omega)
  exact ((smooth_D (M t) n).contDiffAt.pow r).div
    ((smooth_D (poleEnd t) n).contDiffAt.pow (cutoff r))
    (pow_ne_zero _ (D_pos _ _ (ha.trans_lt hx)).ne')

theorem endpoint_vanish (b : ℝ) (n r : ℕ) (hn : n < r) (g : ℝ → ℝ)
    (hg : ContDiffAt ℝ n g b) :
    iteratedDeriv n (fun x => (x - b) ^ r * g x) b = 0 := by
  rw [iteratedDeriv_fun_mul (by fun_prop) hg]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' : i < n + 1 := Finset.mem_range.mp hi
  have hh : iteratedDeriv i (fun x : ℝ => (x - b) ^ r) b = 0 := by
    rw [iteratedDeriv_comp_sub_const i (fun x : ℝ => x ^ r) b]
    simp only [iteratedDeriv_pow, sub_self, zero_pow (show r - i ≠ 0 by omega), mul_zero]
  rw [hh, mul_zero, zero_mul]

theorem pearson_derivative_boundary (r t n : ℕ) (hn : n < r) (H : ℝ → ℝ)
    (hH : ContDiff ℝ n H) :
    iteratedDeriv n (pearsonPrimitive r t H) ((M t : ℝ) + 1) = 0 := by
  let b := (M t : ℝ) + 1
  let g := fun x : ℝ => (-1 : ℝ) ^ r * pearsonG r t x *
    (-x - (poleEnd t : ℝ)) ^ cutoff r * H ((x - 1 / 2) ^ 2)
  have he : pearsonPrimitive r t H = fun x => (x - b) ^ r * g x := by
    funext x
    unfold pearsonPrimitive pearsonA g b
    rw [show -x + (M t : ℝ) + 1 = (-1) * (x - ((M t : ℝ) + 1)) by ring, mul_pow]
    ring
  rw [he]
  apply endpoint_vanish b n r hn g
  have hg := smooth_G r t n b (by unfold b; linarith)
  unfold g
  fun_prop

theorem pearson_derivative_step (r t n : ℕ) (H : ℝ → ℝ) (hH : ContDiff ℝ n H)
    (x : ℝ) (hx : (M t : ℝ) < x) :
    iteratedDeriv n (fun y => weight r t y * pearsonDifference r t H y) x =
    iteratedDeriv n (pearsonPrimitive r t H) (x + 1) -
      iteratedDeriv n (pearsonPrimitive r t H) x := by
  let F := pearsonPrimitive r t H
  have hc : ∀ y : ℝ, (M t : ℝ) < y → ContDiffAt ℝ n F y := by
    intro y hy
    have hg := smooth_G r t n y hy
    unfold F pearsonPrimitive pearsonA
    fun_prop
  have he : (fun y => weight r t y * pearsonDifference r t H y) =ᶠ[𝓝 x]
      (fun y => F (y + 1) - F y) :=
    (eventually_gt_nhds hx).mono fun y hy => weight_pearson_difference r t H y hy
  have hu : ContDiffAt ℝ n (fun y => F (y + 1)) x :=
    ContDiffAt.fun_comp (g := F) (f := fun y : ℝ => y + 1) x
      (hc (x+1) (by linarith only [hx])) (by fun_prop)
  rw [he.iteratedDeriv_eq n, iteratedDeriv_fun_sub hu (hc x hx),
    iteratedDeriv_comp_add_const n F 1]

end UniformOddZeta
