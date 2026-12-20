import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Euler
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# WX-05. Transfer of the Euler germ to compact subdisks

The perturbation of the first d+1 Taylor coefficients is controlled on
one small disk at the origin. The Taylor tail of the exact continuation
is controlled on a larger disk chosen for the evaluation points.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open Filter Metric TheEndOfRH
open scoped Topology

namespace DiskTaylor

def term (f : ℂ → ℂ) (k : ℕ) (w : ℂ) : ℂ :=
  (iteratedDeriv k f 0 / (k.factorial : ℂ)) * w^k

def trunc (f : ℂ → ℂ) (d : ℕ) (w : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (d+1), term f k w

theorem term_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (k : ℕ) (w : ℂ) : term f k w - term g k w = term (f-g) k w := by
  unfold term
  rw [iteratedDeriv_sub (n := k) hf.contDiffAt hg.contDiffAt, sub_div, sub_mul]

theorem term_bound {r M : ℝ} {f : ℂ → ℂ} (hr : 0 < r) (hr' : r < 1)
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hb : ∀ w ∈ sphere (0 : ℂ) r, ‖f w‖ ≤ M)
    (k : ℕ) (w : ℂ) : ‖term f k w‖ ≤ M * (‖w‖ / r)^k := by
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr
    (hf.diffContOnCl_ball (closedBall_subset_ball hr')) hb
  have hk : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [term, norm_mul, norm_div, Complex.norm_natCast, norm_pow]
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc hk.le)
    (pow_nonneg (norm_nonneg w) k)).trans_eq ?_
  rw [div_pow]
  field_simp <;> ring

/-- Absorb both the number of coefficients and the Cauchy cost. -/
theorem cutoff_cost {r : ℝ} (hr : 0 < r) :
    ∀ᶠ X : ℕ in atTop, cutoffDecay X * (2/r)^degree X ≤ (1/2 : ℝ)^degree X := by
  have hg := Real.tendsto_exp_atTop.comp
    (degree_grows.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have hf : Tendsto (fun X : ℕ => ⌊Real.sqrt (Real.log (X : ℝ))⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [hg.eventually (eventually_ge_atTop (4/r)),
    hf.eventually (eventually_ge_atTop 1), eventually_ge_atTop 1] with X he hfloor hx
  have hlog : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hx)
  have hd : (degree X : ℝ) ≤ Real.sqrt (Real.log (X : ℝ)) := by
    rw [degree, max_eq_right hfloor]
    exact Nat.floor_le (Real.sqrt_nonneg _)
  have hsq := (pow_le_pow_left₀ (degree_pos X).le hd 2).trans_eq (Real.sq_sqrt hlog)
  have he' : 2/r ≤ Real.exp ((degree X : ℝ)/2) / 2 := by
    change 4/r ≤ Real.exp ((degree X : ℝ)/2) at he
    rw [show 4/r = 2 * (2/r) by ring] at he
    linarith
  have hh : -(Real.log (X : ℝ)) / 2 + (degree X : ℝ) * ((degree X : ℝ)/2) ≤ 0 := by
    nlinarith
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he' (degree X))
    (decay_pos X).le).trans ?_
  rw [cutoffDecay, div_pow, ← Real.exp_nat_mul, ← mul_div_assoc, ← Real.exp_add,
    div_pow, one_pow]
  exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr hh) (by positivity)

theorem remainder {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {R M q : ℝ} (hR : 0 < R) (hR' : R < 1) (hM : 0 ≤ M)
    (hb : ∀ w ∈ sphere (0 : ℂ) R, ‖f w‖ ≤ M) (hq : 0 ≤ q) (hq' : q < 1)
    (d : ℕ) {w : ℂ} (hw : ‖w‖ < 1) (hc : ‖w‖ / R ≤ q) :
    ‖f w - trunc f d w‖ ≤ (M * q * (1-q)⁻¹) * q^d := by
  let a := fun k => term f k w
  have hs : HasSum a (f w) := by
    have hh := Complex.hasSum_taylorSeries_on_ball hf
      (show w ∈ ball (0 : ℂ) 1 by simpa only [mem_ball, dist_zero_right] using hw)
    refine hh.congr_fun fun k => ?_
    simp only [a, term, sub_zero, smul_eq_mul, div_eq_mul_inv]
    ring
  have htail : f w - trunc f d w = ∑' k, a (k+(d+1)) := by
    have ht := hs.summable.sum_add_tsum_nat_add (d+1)
    rw [hs.tsum_eq] at ht
    exact sub_eq_iff_eq_add'.mpr ht.symm
  have hgeo : HasSum (fun k : ℕ => M * q^(k+(d+1))) ((M * q * (1-q)⁻¹) * q^d) := by
    have h := (hasSum_geometric_of_lt_one hq hq').mul_left (M * q^(d+1))
    rw [show M * q^(d+1) * (1-q)⁻¹ = M * q * (1-q)⁻¹ * q^d by rw [pow_succ]; ring] at h
    refine h.congr_fun fun k => ?_
    rw [pow_add]
    ring
  rw [htail]
  refine tsum_of_norm_bounded hgeo fun k => ?_
  exact (term_bound hR hR' hf hb _ w).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc _) hM)

end DiskTaylor

namespace EulerMatch

open DiskTaylor

variable {H : StripLFamily} {m : H.Object} (A : EulerMatch H m)

theorem coefficient_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X in atTop, ∀ w : ℂ, ‖w‖ ≤ 1 →
      ‖trunc (A.data.germ X) (degree X) w - trunc A.diskValue (degree X) w‖ ≤
        C * (1/2)^degree X := by
  obtain ⟨r, C, hr, hr', hc, hh⟩ := A.germ_bound
  refine ⟨C, hc, ?_⟩
  filter_upwards [hh, cutoff_cost hr] with X hx hcost
  intro w hw
  have hg := A.data.germ_diff X
  have hu := A.diskValue_diff
  have hb (z : ℂ) (hz : z ∈ sphere (0 : ℂ) r) :
      ‖(A.data.germ X - A.diskValue) z‖ ≤ C * cutoffDecay X :=
    hx z (le_of_eq (by simpa only [mem_sphere, dist_zero_right] using hz))
  have hv : 0 ≤ C * cutoffDecay X := mul_nonneg hc (decay_pos X).le
  have hterm (k : ℕ) (hk : k ∈ Finset.range (degree X + 1)) :
      ‖term (A.data.germ X) k w - term A.diskValue k w‖ ≤
        C * cutoffDecay X * (1/r)^degree X := by
    rw [DiskTaylor.term_sub (hg.analyticOnNhd isOpen_ball _ (mem_ball_self one_pos))
      (hu.analyticOnNhd isOpen_ball _ (mem_ball_self one_pos))]
    refine (term_bound hr hr' (hg.sub hu) hb k w).trans ?_
    apply mul_le_mul_of_nonneg_left _ hv
    exact (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hw hr.le) k).trans
      (pow_le_pow_right₀ ((one_le_div₀ hr).mpr hr'.le) (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
  have hn : (↑(degree X + 1) : ℝ) ≤ (2 : ℝ)^degree X := by
    exact_mod_cast (show degree X + 1 ≤ (2 : ℕ)^degree X from Nat.lt_pow_self (by decide))
  rw [trunc, trunc, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
  refine (mul_le_mul_of_nonneg_right hn (mul_nonneg hv (by positivity))).trans ?_
  calc
    _ = C * (cutoffDecay X * (2/r)^degree X) := by
      rw [div_pow, div_pow, one_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcost hc

theorem disk_error {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ᶠ X in atTop, ∀ w : ℂ, ‖w‖ ≤ ρ →
      ‖trunc (A.data.germ X) (degree X) w - A.diskValue w‖ ≤ C * q ^ degree X := by
  obtain ⟨R, hr, hR⟩ := exists_between hρ'
  have hR0 := hρ.trans hr
  have hS : sphere (0 : ℂ) R ⊆ ball 0 1 :=
    sphere_subset_closedBall.trans (closedBall_subset_ball hR)
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) R).exists_bound_of_continuousOn
    (A.diskValue_diff.continuousOn.mono hS)
  let q := max (1/2 : ℝ) (ρ/R)
  have hq : 0 ≤ q := le_trans (by norm_num : (0 : ℝ) ≤ 1/2) (le_max_left _ _)
  have hq' : q < 1 := max_lt (by norm_num) ((div_lt_one₀ hR0).mpr hr)
  obtain ⟨C, hc, hh⟩ := A.coefficient_error
  have hpos := sub_pos.mpr hq'
  have hm : 0 ≤ max 0 M := le_max_left _ _
  refine ⟨C + max 0 M * q * (1-q)⁻¹, q, by positivity, hq, hq', ?_⟩
  filter_upwards [hh] with X hx
  intro w hw
  have ht := DiskTaylor.remainder A.diskValue_diff hR0 hR hm
    (fun z hz => (hM z hz).trans (le_max_right _ _)) hq hq' (degree X)
    (hw.trans_lt hρ') ((div_le_div_of_nonneg_right hw hR0.le).trans (le_max_right _ _))
  rw [add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (trunc A.diskValue (degree X) w) _).trans ?_
  apply add_le_add
  · exact (hx w (hw.trans hρ'.le)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (le_max_left _ _) _) hc)
  · rw [norm_sub_rev]
    exact ht

end EulerMatch

end Secondgen.Admission.OddURH.WX05

end
