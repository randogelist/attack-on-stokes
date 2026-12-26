import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Ring

/-!
Atomic Cauchy transforms. The sites are real and may accumulate. Boundary
recovery uses a vertical limit, so no isolated-pole assumption is necessary.
-/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.HerglotzDynamics

open Filter
open scoped Topology

def cauchy (p : ℕ → ℝ) (w : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' n, w n / ((p n : ℂ) - z)

theorem cauchy_height (x : ℝ) (z : ℂ) : z.im ≤ ‖(x : ℂ) - z‖ := by
  apply (le_abs_self z.im).trans
  simpa only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] using
    Complex.abs_im_le_norm ((x : ℂ) - z)

theorem cauchy_term_bound (x : ℝ) (a : ℂ) {z : ℂ} {b : ℝ}
    (hb : 0 < b) (hz : b ≤ z.im) : ‖a / ((x : ℂ) - z)‖ ≤ ‖a‖ / b := by
  rw [norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hb (hz.trans (cauchy_height x z))

theorem cauchy_summable (p : ℕ → ℝ) {w : ℕ → ℂ}
    (hw : Summable (fun n => ‖w n‖)) {z : ℂ} (hz : 0 < z.im) :
    Summable (fun n => w n / ((p n : ℂ) - z)) :=
  (hw.div_const z.im).of_norm_bounded fun n =>
    cauchy_term_bound (z := z) (p n) (w n) hz le_rfl

theorem cauchy_uniform (p : ℕ → ℝ) {w : ℕ → ℂ}
    (hw : Summable (fun n => ‖w n‖)) {b : ℝ} (hb : 0 < b) :
    TendstoUniformlyOn
      (fun s : Finset ℕ => fun z : ℂ => ∑ n ∈ s, w n / ((p n : ℂ) - z))
      (cauchy p w) atTop {z : ℂ | b ≤ z.im} :=
  tendstoUniformlyOn_tsum (f := fun n (z : ℂ) => w n / ((p n : ℂ) - z))
    (s := {z : ℂ | b ≤ z.im}) (hw.div_const b)
    (fun n z hz => cauchy_term_bound (z := z) (p n) (w n) hb hz)

theorem cauchy_differentiable (p : ℕ → ℝ) {w : ℕ → ℂ}
    (hw : Summable (fun n => ‖w n‖)) {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ (cauchy p w) z := by
  let U := {u : ℂ | z.im / 2 < u.im}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hh : 0 < z.im / 2 := half_pos hz
  have hd : DifferentiableOn ℂ (cauchy p w) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (F := fun n u => w n / ((p n : ℂ) - u)) (hw.div_const (z.im / 2)) ?_ ho ?_
    · intro n u hu
      change z.im / 2 < u.im at hu
      have hn : (p n : ℂ) - u ≠ 0 :=
        norm_pos_iff.mp ((hh.trans hu).trans_le (cauchy_height (p n) u))
      have hden : DifferentiableAt ℂ (fun t : ℂ => (p n : ℂ) - t) u :=
        (differentiableAt_const (𝕜 := ℂ) (x := u) (p n : ℂ)).sub differentiableAt_id
      exact ((differentiableAt_const (𝕜 := ℂ) (x := u) (w n)).div hden hn).differentiableWithinAt
    · intro n u hu
      change z.im / 2 < u.im at hu
      exact cauchy_term_bound (z := u) (p n) (w n) hh hu.le
  exact hd.differentiableAt (ho.mem_nhds (show z ∈ U from half_lt_self hz))

theorem cauchy_recover {p : ℕ → ℝ} (hp : Function.Injective p) {w : ℕ → ℂ}
    (hw : Summable (fun n => ‖w n‖)) (k : ℕ) :
    Tendsto (fun y : ℝ => (-Complex.I * (y : ℂ)) *
      cauchy p w ((p k : ℂ) + Complex.I * (y : ℂ))) (𝓝[>] 0) (𝓝 (w k)) := by
  let f (y : ℝ) (n : ℕ) := (-Complex.I * (y : ℂ)) *
    (w n / ((p n : ℂ) - ((p k : ℂ) + Complex.I * (y : ℂ))))
  have hpos : ∀ᶠ (y : ℝ) in 𝓝[>] 0, 0 < y := self_mem_nhdsWithin
  have hpt : ∀ n : ℕ, Tendsto (fun y => f y n) (𝓝[>] 0)
      (𝓝 (if n = k then w n else 0)) := by
    intro n
    by_cases hn : n = k
    · subst n
      rw [if_pos rfl]
      apply tendsto_const_nhds.congr'
      filter_upwards [hpos] with y hy
      have hne : -Complex.I * (y : ℂ) ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hy.ne')
      have he : (p k : ℂ) - ((p k : ℂ) + Complex.I * (y : ℂ)) =
          -Complex.I * (y : ℂ) := by ring
      dsimp only [f]
      rw [he, mul_div_cancel₀ _ hne]
    · rw [if_neg hn]
      have hne : (p n : ℂ) - (p k : ℂ) ≠ 0 :=
        sub_ne_zero.mpr fun h => hn (hp (Complex.ofReal_injective h))
      have ht : Tendsto (fun y : ℝ => (y : ℂ)) (𝓝[>] 0) (𝓝 0) := by
        simpa only [Complex.ofReal_zero] using
          (Complex.continuous_ofReal.tendsto 0).mono_left
            (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have hd : Tendsto (fun y : ℝ =>
          (p n : ℂ) - ((p k : ℂ) + Complex.I * (y : ℂ))) (𝓝[>] 0)
          (𝓝 ((p n : ℂ) - (p k : ℂ))) := by
        simpa only [mul_zero, add_zero] using!
          (tendsto_const_nhds (x := (p n : ℂ))).sub
            ((ht.const_mul Complex.I).const_add (p k : ℂ))
      simpa only [f, mul_zero, zero_mul] using! (ht.const_mul (-Complex.I)).mul
        ((tendsto_const_nhds (x := w n)).div hd hne)
  have hbound : ∀ᶠ (y : ℝ) in 𝓝[>] 0, ∀ n, ‖f y n‖ ≤ ‖w n‖ := by
    filter_upwards [hpos] with y hy n
    have him : y ≤ ((p k : ℂ) + Complex.I * (y : ℂ)).im := by simp
    dsimp only [f]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hy]
    have hb := cauchy_term_bound (z := (p k : ℂ) + Complex.I * (y : ℂ)) (p n) (w n) hy him
    exact (mul_le_mul_of_nonneg_left hb hy.le).trans_eq (mul_div_cancel₀ _ hy.ne')
  have hlim := tendsto_tsum_of_dominated_convergence (f := f)
    (g := fun n => if n = k then w n else 0) hw hpt hbound
  rw [tsum_ite_eq k w] at hlim
  simpa only [f, cauchy, tsum_mul_left] using! hlim

theorem cauchy_injective {p : ℕ → ℝ} (hp : Function.Injective p) {w v : ℕ → ℂ}
    (hw : Summable (fun n => ‖w n‖)) (hv : Summable (fun n => ‖v n‖))
    (h : ∀ z : ℂ, 0 < z.im → cauchy p w z = cauchy p v z) : w = v := by
  funext k
  refine tendsto_nhds_unique ((cauchy_recover hp hw k).congr' ?_) (cauchy_recover hp hv k)
  have hpos : ∀ᶠ (y : ℝ) in 𝓝[>] 0, 0 < y := self_mem_nhdsWithin
  filter_upwards [hpos] with y hy
  exact congrArg (fun a : ℂ => (-Complex.I * (y : ℂ)) * a)
    (h ((p k : ℂ) + Complex.I * (y : ℂ)) (by simpa using hy))

end EmporerAllDimensions.HerglotzDynamics
end
