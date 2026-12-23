import PrimeRows
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section
namespace M149.Anchored
open MeasureTheory Real GPArithmetic.M40.RR Set DirichletCharacter
open scoped Classical

-- Gamma contribution relative to s = 2.
def kern (x r : ℝ) :=
  (r*(1-x) - r⁻¹*max (1-r⁻¹*x) 0)/(1-r^2)
def part (e o x r : ℝ) := (e+o*r)*kern x r
def D (e o y : ℝ) := y * ∫ r in (0:ℝ)..1, part e o y⁻¹ r

variable {x r e o : ℝ}

theorem small_kern (hx : x ∈ unitI) (hr : 0 ≤ r) (h : r ≤ x) :
    0 ≤ kern x r ∧ kern x r ≤ 1 := by
  rcases hr.eq_or_lt with he|hp
  · subst r; simp [kern]
  rcases (h.trans hx.2).eq_or_lt with he|ht
  · subst r; simp [kern]
  have hi : 1 ≤ r⁻¹*x := by rw [← div_eq_inv_mul,le_div_iff₀ hp,one_mul];exact h
  have hn : 0 < 1-r^2 := by nlinarith
  rw [kern,max_eq_right (sub_nonpos.mpr hi),mul_zero,sub_zero]
  exact ⟨div_nonneg (mul_nonneg hr (sub_nonneg.mpr hx.2)) hn.le,
    (div_le_one hn).mpr (by nlinarith [mul_le_mul_of_nonneg_left h hr])⟩

theorem large_kern (hx : x ∈ unitI) (hr : 0 < r) (hr1 : r ≤ 1) (h : x ≤ r) :
    -(1-x)*r⁻¹ ≤ kern x r ∧ kern x r ≤ x/r^2 := by
  have h0 := hx.1
  have h1 := hx.2
  rcases hr1.eq_or_lt with hr1|ht
  · subst r; simp [kern]; constructor <;> linarith
  have hi : r⁻¹*x ≤ 1 := by rw [← div_eq_inv_mul,div_le_iff₀ hr,one_mul];exact h
  have hn : 0 < 1-r^2 := by nlinarith
  have he : kern x r = -(1-x)*r⁻¹ + x/(r^2*(1+r)) := by
    rw [kern,max_eq_left (sub_nonneg.mpr hi)]
    field_simp
    ring
  rw [he]
  have hl : -(1-x)*r⁻¹ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  exact ⟨le_add_of_nonneg_right (by positivity),
    (add_le_of_nonpos_left hl).trans (div_le_div_of_nonneg_left h0 (by positivity)
      (le_mul_of_one_le_right (sq_nonneg _) (by linarith)))⟩

theorem kern_bound (hx : x ∈ unitI) (hr : r ∈ unitI) : |x * kern x r| ≤ 1 := by
  have hp := hx.1
  rw [abs_le]
  rcases le_or_gt r x with h|h
  · obtain ⟨hl,hu⟩ := small_kern hx hr.1 h
    exact ⟨by linarith [mul_nonneg hp hl],mul_le_one₀ hx.2 hl hu⟩
  have ht := hp.trans_lt h
  obtain ⟨hl,hu⟩ := large_kern hx ht hr.2 h.le
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hl hp)
    rw [← mul_assoc,← div_eq_mul_inv,le_div_iff₀ ht]
    nlinarith
  · refine (mul_le_mul_of_nonneg_left hu hp).trans ?_
    rw [← mul_div_assoc,div_le_one (by positivity)]
    nlinarith

theorem coeff_bounds (he : 0 ≤ e) (ho : 0 ≤ o) (hr : r ∈ unitI) :
    0 ≤ e+o*r ∧ e+o*r ≤ e+o :=
  ⟨add_nonneg he (mul_nonneg ho hr.1),add_le_add_right (mul_le_of_le_one_right ho hr.2) e⟩

theorem part_bound (he : 0 ≤ e) (ho : 0 ≤ o) (hx : x ∈ unitI) (hr : r ∈ unitI) :
    |x * part e o x r| ≤ e+o := by
  obtain ⟨ha,hb⟩ := coeff_bounds he ho hr
  rw [part,mul_left_comm,abs_mul,abs_of_nonneg ha]
  exact (mul_le_of_le_one_right ha (kern_bound hx hr)).trans hb

theorem part_int (he : 0 ≤ e) (ho : 0 ≤ o) (hp : 0 < x) (hx : x ≤ 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    IntervalIntegrable (part e o x) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hm : Measurable (part e o x) := by unfold part kern; fun_prop
  refine (integrable_const ((e+o)/x)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hb' := part_bound he ho (show x ∈ unitI from ⟨hp.le,hx⟩)
    (show r ∈ unitI from ⟨ha.trans hr.1.le,hr.2.trans hb⟩)
  rw [Real.norm_eq_abs,le_div_iff₀ hp,mul_comm]
  rwa [abs_mul,abs_of_nonneg hp.le] at hb'

def kernelRow (e o x r : ℝ) := x^2 * part e o x r
theorem row_D (e o x : ℝ) : row (D e o) x = ∫ r in (0:ℝ)..1, kernelRow e o x r := by
  simp only [row,D,inv_inv,kernelRow,intervalIntegral.integral_const_mul]
  rcases eq_or_ne x 0 with rfl|hx
  · simp
  field_simp

theorem kernelRow_bound (he : 0 ≤ e) (ho : 0 ≤ o) (hx : x ∈ unitI) (hr : r ∈ unitI) :
    ‖kernelRow e o x r‖ ≤ e+o := by
  rw [kernelRow, sq,mul_assoc,Real.norm_eq_abs,abs_mul,abs_of_nonneg hx.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hx.2).trans (part_bound he ho hx hr)

theorem row_D_cont (he : 0 ≤ e) (ho : 0 ≤ o) :
    ContinuousOn (row (D e o)) unitI := by
  simp_rw [show row (D e o) = fun x => ∫ r in Ioc (0:ℝ) 1, kernelRow e o x r from
    funext fun x => (row_D e o x).trans (intervalIntegral.integral_of_le zero_le_one)]
  refine continuousOn_of_dominated (bound := fun _ => e+o) ?_ ?_ (integrable_const _) ?_
  · intro x _
    exact (show Measurable (kernelRow e o x) by unfold kernelRow part kern; fun_prop).aestronglyMeasurable
  · intro x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact kernelRow_bound he ho hx ⟨hr.1.le,hr.2⟩
  · apply Filter.Eventually.of_forall
    intro r
    unfold kernelRow part kern
    fun_prop

end M149.Anchored
end
