import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06RealSeries
import Mathlib.NumberTheory.LSeries.Positivity
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Data.Complex.BigOperators
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# WX-06. Landau's obstruction at the real abscissa

After removal of any finite head, the derivatives of the continued tail
alternate at a real center in the convergence half-plane. Its Taylor
series stays nonnegative to the left of the center inside the disk.
This bounds every partial sum at a common point left of the abscissa.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open Filter
open scoped ComplexOrder Topology

private theorem landau_taylor {F : ℂ → ℂ} {x y r : ℝ}
    (hf : DifferentiableOn ℂ F (Metric.ball (x : ℂ) r))
    (halt : ∀ n : ℕ, 0 ≤ (-1 : ℂ)^n * iteratedDeriv n F (x : ℂ))
    (hyx : y ≤ x) (hy : (y : ℂ) ∈ Metric.ball (x : ℂ) r) :
    0 ≤ F (y : ℂ) := by
  rw [← Complex.taylorSeries_eq_on_ball' hy hf]
  refine tsum_nonneg fun n => ?_
  have hc : (0 : ℂ) ≤ (n.factorial : ℂ)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.zero_le_real]
    positivity
  have hp : (0 : ℂ) ≤ ((x : ℂ) - y)^n := by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_pow, Complex.zero_le_real]
    exact pow_nonneg (sub_nonneg.mpr hyx) n
  calc
    0 ≤ (n.factorial : ℂ)⁻¹ * ((-1 : ℂ)^n * iteratedDeriv n F (x : ℂ)) *
        ((x : ℂ) - y)^n := mul_nonneg (mul_nonneg hc (halt n)) hp
    _ = _ := by
      rw [show (y : ℂ) - x = (-1 : ℂ) * ((x : ℂ) - y) by ring, mul_pow]
      ring

private def landauHead (a : ℕ → ℂ) (N n : ℕ) : ℂ :=
  if n < N then a n else 0

private theorem landau_head_sum (a : ℕ → ℂ) (N : ℕ) (s : ℂ) :
    LSeriesHasSum (landauHead a N) s (∑ n ∈ Finset.range N, LSeries.term a s n) := by
  have he : (∑ n ∈ Finset.range N, LSeries.term a s n) =
      ∑ n ∈ Finset.range N, LSeries.term (landauHead a N) s n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [LSeries.term_def, landauHead, if_pos (Finset.mem_range.mp hn)]
  rw [he, LSeriesHasSum]
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  have hn' : ¬ n < N := fun h => hn (Finset.mem_range.mpr h)
  simp [LSeries.term_def, landauHead, hn']

private theorem landau_partial {a : ℕ → ℂ} {g : ℂ → ℂ} {x y r : ℝ}
    (ha : 0 ≤ a) (hx : LSeries.abscissaOfAbsConv a < (x : EReal))
    (hg : DifferentiableOn ℂ g (Metric.ball (x : ℂ) r))
    (he : ∀ᶠ z : ℂ in 𝓝 (x : ℂ), LSeriesSummable a z ∧ g z = LSeries a z)
    (hyx : y ≤ x) (hy : (y : ℂ) ∈ Metric.ball (x : ℂ) r) (N : ℕ) :
    (∑ n ∈ Finset.range N, LSeries.term a y n) ≤ g y := by
  let t := a - landauHead a N
  let F : ℂ → ℂ := fun z => g z - ∑ n ∈ Finset.range N, LSeries.term a z n
  have ht : 0 ≤ t := by
    intro n
    change 0 ≤ a n - landauHead a N n
    by_cases hn : n < N
    · simp [landauHead, hn]
    · rw [landauHead, if_neg hn, sub_zero]
      exact ha n
  have ht' : t =ᶠ[atTop] a := by
    filter_upwards [eventually_ge_atTop N] with n hn
    change a n - landauHead a N n = a n
    rw [landauHead, if_neg (not_lt.mpr hn), sub_zero]
  have htx : LSeries.abscissaOfAbsConv t < (x : EReal) :=
    (LSeries.abscissaOfAbsConv_congr' ht').trans_lt hx
  have hF : F =ᶠ[𝓝 (x : ℂ)] LSeries t := by
    filter_upwards [he] with z hz
    change g z - (∑ n ∈ Finset.range N, LSeries.term a z n) = LSeries t z
    rw [hz.2]
    exact (hz.1.LSeriesHasSum.sub (landau_head_sum a N z)).LSeries_eq.symm
  have hdiff : DifferentiableOn ℂ F (Metric.ball (x : ℂ) r) := by
    have hd : Differentiable ℂ (fun z => ∑ n ∈ Finset.range N, LSeries.term a z n) :=
      Differentiable.fun_sum (A := fun n z => LSeries.term a z n)
        (fun n _ z => (LSeries.hasDerivAt_term a n z).differentiableAt)
    exact hg.sub hd.differentiableOn
  have halt (n : ℕ) : 0 ≤ (-1 : ℂ)^n * iteratedDeriv n F (x : ℂ) := by
    rw [hF.iteratedDeriv_eq n]
    exact LSeries.iteratedDeriv_alternating ht htx n
  apply sub_nonneg.mp
  exact landau_taylor hdiff halt hyx hy

/-- A nonnegative Dirichlet series with a finite abscissa of absolute
convergence cannot have a holomorphic continuation through that real point. -/
theorem landau {a : ℕ → ℂ} {b : ℝ} {g : ℂ → ℂ}
    (ha : 0 ≤ a) (hb : LSeries.abscissaOfAbsConv a = (b : EReal))
    (hg : AnalyticAt ℂ g b)
    (he : ∀ᶠ x : ℂ in 𝓝 (b : ℂ), b < x.re → g x = LSeries a x) : False := by
  obtain ⟨r, hr, hreg⟩ := Metric.eventually_nhds_iff_ball.mp
    (hg.eventually_analyticAt.and he)
  let x := b + r/4
  let y := b - r/4
  let R := 3*r/4
  have hx : b < x := by dsimp [x]; linarith only [hr]
  have hy : y < b := by dsimp [y]; linarith only [hr]
  have hR : 0 < R := by dsimp [R]; positivity
  have hdist : dist (x : ℂ) (b : ℂ) = r/4 := by
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_of_nonneg (sub_nonneg.mpr hx.le)]
    dsimp [x]
    ring
  have hball : Metric.ball (x : ℂ) R ⊆ Metric.ball (b : ℂ) r := by
    intro z hz
    rw [Metric.mem_ball] at hz ⊢
    refine (dist_triangle z (x : ℂ) (b : ℂ)).trans_lt ?_
    rw [hdist]
    dsimp [R] at hz
    linarith only [hz]
  have hy' : (y : ℂ) ∈ Metric.ball (x : ℂ) R := by
    rw [Metric.mem_ball, dist_comm, dist_eq_norm, ← Complex.ofReal_sub,
      Complex.norm_of_nonneg (sub_nonneg.mpr (hy.trans hx).le)]
    dsimp [x, y, R]
    linarith only [hr]
  have hd : DifferentiableOn ℂ g (Metric.ball (x : ℂ) R) :=
    fun z hz => (hreg z (hball hz)).1.differentiableAt.differentiableWithinAt
  have hloc : ∀ᶠ z : ℂ in 𝓝 (x : ℂ), LSeriesSummable a z ∧ g z = LSeries a z := by
    have ho : IsOpen {z : ℂ | b < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hx' : (x : ℂ) ∈ {z : ℂ | b < z.re} := by simpa using hx
    filter_upwards [Metric.ball_mem_nhds (x : ℂ) hR, ho.mem_nhds hx'] with z hz hz'
    change b < z.re at hz'
    exact ⟨LSeriesSummable_of_abscissaOfAbsConv_lt_re
      (hb.trans_lt (EReal.coe_lt_coe_iff.mpr hz')), (hreg z (hball hz)).2 hz'⟩
  have hs : LSeriesSummable a y := by
    unfold LSeriesSummable
    apply Summable.of_norm
    refine summable_of_sum_range_le (c := (g y).re) (fun n => norm_nonneg _) ?_
    intro N
    have hle := landau_partial ha (hb.trans_lt (EReal.coe_lt_coe_iff.mpr hx))
      hd hloc (hy.trans hx).le hy' N
    have hreal := (Complex.le_def.mp hle).1
    rw [Complex.re_sum] at hreal
    refine le_trans ?_ hreal
    refine le_of_eq (Finset.sum_congr rfl ?_)
    intro n _
    have hn := Complex.eq_coe_norm_of_nonneg
      (LSeries.term_nonneg (a := a) (n := n) (ha n) y)
    exact (congrArg Complex.re hn).symm
  have hle := hs.abscissaOfAbsConv_le
  rw [hb, Complex.ofReal_re] at hle
  exact (not_le_of_gt (EReal.coe_lt_coe_iff.mpr hy)) hle

#print axioms landau_taylor
#print axioms landau_head_sum
#print axioms landau_partial
#print axioms landau

end Secondgen.Admission.OddURH.WX06

end
