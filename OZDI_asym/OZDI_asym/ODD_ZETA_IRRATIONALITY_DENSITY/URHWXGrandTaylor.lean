import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandGrowth
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Taylor bounds for the WX-04 polynomials

An estimate for the error in the truncated coefficients on one expanding
disk has two uses. It gives compact convergence, including the derivatives
at both anchors. It also transfers a growth bound for H to the circles
used to count roots. No root localization enters these arguments.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandReadout

open Filter Metric
open scoped Topology

variable {Z : ℂ → Prop}

theorem degree_grows : Tendsto degree atTop atTop := by
  have hc : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  exact tendsto_nat_floor_atTop.comp
    (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp hc))

/-- Center the germ at the point where the completion is normalized. -/
def Completion.shifted (D : Completion Z) (w : ℂ) : ℂ := D.H (5/2 + w)

theorem Completion.shifted_diff (D : Completion Z) : Differentiable ℂ D.shifted :=
  D.entire.comp (show Differentiable ℂ (fun w : ℂ => 5/2 + w) by fun_prop)

namespace Taylor

def term (f : ℂ → ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  (k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0 * (z - 5/2)^k

def truncation (f : ℂ → ℂ) (d : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (d+1), term f k z

theorem poly_eval (E : EulerData) (X : ℕ) (z : ℂ) :
    (E.poly X).eval z = truncation (E.germ X) (degree X) z := by
  rw [truncation, Finset.sum_range_succ', add_comm _ (term _ 0 _)]
  simp only [EulerData.poly, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X]
  have h0 : term (E.germ X) 0 z = 1 := by simp [term, E.germ_zero]
  rw [h0]
  refine congrArg (fun t : ℂ => 1 + t) (Finset.sum_congr rfl ?_)
  intro k _
  rw [term, div_eq_inv_mul]

theorem term_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (k : ℕ) (z : ℂ) : term (f - g) k z = term f k z - term g k z := by
  unfold term
  rw [iteratedDeriv_sub (n := k) hf.contDiffAt hg.contDiffAt, mul_sub, sub_mul]

theorem term_bound {r M : ℝ} {f : ℂ → ℂ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ f (ball 0 r)) (hb : ∀ w ∈ sphere (0 : ℂ) r, ‖f w‖ ≤ M)
    (k : ℕ) (z : ℂ) :
    ‖term f k z‖ ≤ M * (‖z - 5/2‖ / r)^k := by
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr hf hb
  have hk : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [term, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
  calc
    _ ≤ (k.factorial : ℝ)⁻¹ * ((k.factorial : ℝ) * M / r^k) * ‖z - 5/2‖^k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity)) (by positivity)
    _ = _ := by
      rw [div_pow]
      field_simp

theorem half_bound {R M : ℝ} {f : ℂ → ℂ} (hR : 0 < R) (hM : 0 ≤ M)
    (hf : Differentiable ℂ f) (hb : ∀ w ∈ sphere (0 : ℂ) (2*R), ‖f w‖ ≤ M)
    (k : ℕ) (z : ℂ) (hz : ‖z - 5/2‖ ≤ R) :
    ‖term f k z‖ ≤ M * (1/2)^k := by
  refine (term_bound (by positivity) hf.diffContOnCl hb k z).trans ?_
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ k) hM
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem truncation_bound {R M : ℝ} {f : ℂ → ℂ} (hR : 0 < R) (hM : 0 ≤ M)
    (hf : Differentiable ℂ f) (hb : ∀ w ∈ sphere (0 : ℂ) (2*R), ‖f w‖ ≤ M)
    (d : ℕ) (z : ℂ) (hz : ‖z - 5/2‖ ≤ R) :
    ‖truncation f d z‖ ≤ 2*M := by
  unfold truncation
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (fun k _ => half_bound hR hM hf hb k z hz)).trans ?_)
  rw [← Finset.mul_sum, mul_comm 2 M]
  exact mul_le_mul_of_nonneg_left (sum_geometric_two_le _) hM

theorem tsum_term (D : Completion Z) (z : ℂ) :
    ∑' k, term D.shifted k z = D.H z := by
  have hz : D.shifted (z - 5/2) = D.H z := by
    unfold Completion.shifted
    rw [add_comm, sub_add_cancel]
  simpa only [term, sub_zero, hz] using
    Complex.taylorSeries_eq_of_entire' 0 (z - 5/2) D.shifted_diff

theorem uniform_truncation (D : Completion Z) {R : ℝ} (hR : 0 < R) :
    TendstoUniformlyOn (fun d => truncation D.shifted d) D.H atTop
      (closedBall (5/2 : ℂ) R) := by
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : ℂ) (2*R)).exists_bound_of_continuousOn
    D.shifted_diff.continuous.continuousOn
  have hb : ∀ w ∈ sphere (0 : ℂ) (2*R), ‖D.shifted w‖ ≤ max 0 B :=
    fun w hw => (hB w hw).trans (le_max_right _ _)
  have hs : Summable (fun k : ℕ => max 0 B * (1/2 : ℝ)^k) :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).mul_left _
  have hu : TendstoUniformlyOn
      (fun N z => ∑ k ∈ Finset.range N, term D.shifted k z)
      D.H atTop (closedBall (5/2 : ℂ) R) := by
    refine (tendstoUniformlyOn_tsum_nat (f := term D.shifted) hs
      (s := closedBall (5/2 : ℂ) R) (fun k z hz =>
        half_bound hR (le_max_left _ _) D.shifted_diff hb k z
          (mem_closedBall_iff_norm.mp hz))).congr_right ?_
    intro z _
    exact tsum_term D z
  exact fun v hv => (tendsto_add_atTop_nat 1).eventually (hu v hv)

end Taylor

/-- This radius covers every circle where the degree bound alone is
insufficient. -/
def outerRadius (X : ℕ) : ℝ := 2 * (scale X + 5/2)

def Approximation (D : Completion Z) (E : EulerData) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop, ∀ z : ℂ, ‖z - 5/2‖ ≤ outerRadius X →
    ‖(E.poly X).eval z - Taylor.truncation D.shifted (degree X) z‖ ≤ ε

/-- A logarithmic growth bound for the completion on a dyadic sequence
of circles. For order strictly below two, the factor q can be taken below 4. -/
def Completion.Growth (D : Completion Z) : Prop :=
  ∃ C q : ℝ, 0 ≤ C ∧ 2 ≤ q ∧ q < 4 ∧ ∀ n : ℕ,
    ∀ w ∈ sphere (0 : ℂ) (2 * circleRadius n), ‖D.shifted w‖ ≤ Real.exp (C * q^n)

namespace Approximation

variable {D : Completion Z} {E : EulerData}

theorem circles (h : Approximation D E) (growth : D.Growth) : CircleGrowth E := by
  obtain ⟨C, q, hC, hq, hq4, hH⟩ := growth
  refine ⟨C, q, hC, hq, hq4, ?_⟩
  filter_upwards [h 1 one_pos] with X he
  intro n hn z hz
  have hr : circleRadius n ≤ outerRadius X := by
    unfold circleRadius outerRadius
    linarith
  have hd : ‖z - 5/2‖ = circleRadius n := mem_sphere_iff_norm.mp hz
  have ht := Taylor.truncation_bound (circleRadius_pos n) (Real.exp_pos _).le
    D.shifted_diff (hH n) (degree X) z hd.le
  have hq0 : 0 ≤ q := by linarith
  have hm : 1 ≤ Real.exp (C * q^n) := Real.one_le_exp (by positivity)
  have hx := norm_sub_norm_le ((E.poly X).eval z) (Taylor.truncation D.shifted (degree X) z)
  linarith only [hx, he z (hd.le.trans hr), ht, hm]

theorem compact (h : Approximation D E) :
    TendstoLocallyUniformlyOn (fun X z => (E.poly X).eval z) D.H atTop Set.univ := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro K _ hK
  obtain ⟨r, hr⟩ := (isBounded_iff_subset_closedBall (5/2 : ℂ)).mp hK.isBounded
  let R := max 1 r
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hsub : K ⊆ closedBall (5/2 : ℂ) R := hr.trans (closedBall_subset_closedBall (le_max_right _ _))
  have ht := Taylor.uniform_truncation D hR
  refine Metric.tendstoUniformlyOn_iff.mpr (fun ε hε => ?_)
  filter_upwards [h (ε/2) (half_pos hε), scale_grows.eventually (eventually_ge_atTop R),
    degree_grows.eventually (Metric.tendstoUniformlyOn_iff.mp ht (ε/2) (half_pos hε))] with X he hs hu
  intro z hz
  have hz' : ‖z - 5/2‖ ≤ R := mem_closedBall_iff_norm.mp (hsub hz)
  have hO : R ≤ outerRadius X := by
    unfold outerRadius
    linarith
  refine lt_of_le_of_lt (dist_triangle _ (Taylor.truncation D.shifted (degree X) z) _) ?_
  rw [dist_comm (Taylor.truncation _ _ z), dist_eq_norm ((E.poly X).eval z)]
  exact (add_lt_add_of_lt_of_le (hu z (hsub hz)) (he z (hz'.trans hO))).trans_eq
    (add_halves ε)

theorem jet (h : Approximation D E) (x : ℂ) : JetLimit D E x := by
  have hf : ∀ᶠ X in atTop, DifferentiableOn ℂ (fun z => (E.poly X).eval z) Set.univ :=
    Eventually.of_forall (fun X => (E.poly X).differentiable.differentiableOn)
  refine ⟨h.compact.tendsto_at (Set.mem_univ x), ?_⟩
  simpa only [Function.comp_apply, Polynomial.deriv] using
    (h.compact.deriv hf isOpen_univ).tendsto_at (Set.mem_univ x)

theorem anchors (h : Approximation D E) : AnchorLimits D E :=
  fun _ => ⟨h.jet _, h.jet _⟩

end Approximation

end Secondgen.Admission.OddURH.GrandReadout

end
