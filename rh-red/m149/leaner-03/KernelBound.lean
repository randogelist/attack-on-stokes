import Kernel
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section
namespace M149.Anchored
open MeasureTheory Real GPArithmetic.M40.RR Set DirichletCharacter
open scoped Classical

variable {e o x : ℝ}

theorem part_interval (he : 0 ≤ e) (ho : 0 ≤ o) (hp : 0 < x) (hx : x ≤ 1) :
    -((e+o)*(1-x)*log (1/x)) ≤ (∫ r in (0:ℝ)..1, part e o x r) ∧
    (∫ r in (0:ℝ)..1, part e o x r) ≤ e+o := by
  have ha := part_int he ho hp hx (a := 0) (b := x) le_rfl hx hp.le
  have hb := part_int he ho hp hx (a := x) (b := 1) hp.le le_rfl hx
  have hd := add_nonneg he ho
  have hf : ContinuousOn (fun r : ℝ => r⁻¹) (Icc x 1) :=
    continuousOn_id.inv₀ (fun _ hr => (hp.trans_le hr.1).ne')
  have hg : ContinuousOn (fun r : ℝ => 1/r^2) (Icc x 1) :=
    continuousOn_const.div (continuous_id.pow 2).continuousOn
      (fun r hr => pow_ne_zero _ (hp.trans_le hr.1).ne')
  have hgi := hg.intervalIntegrable_of_Icc (μ := volume) hx
  have ht : (∫ r in x..1, 1/r^2) = x⁻¹-1 := by
    have hh : ∀ r ∈ uIcc x 1, HasDerivAt (fun t : ℝ => -t⁻¹) (1/r^2) r := by
      rw [uIcc_of_le hx]
      intro r hr
      simpa [neg_div] using! ((hasDerivAt_id' r).inv (hp.trans_le hr.1).ne').neg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hh hgi]
    simp
    ring
  have hl : 0 ≤ ∫ r in (0:ℝ)..x, part e o x r := by
    apply intervalIntegral.integral_nonneg hp.le
    intro r hr
    exact mul_nonneg (coeff_bounds he ho ⟨hr.1,hr.2.trans hx⟩).1
      (small_kern ⟨hp.le,hx⟩ hr.1 hr.2).1
  have hu : (∫ r in (0:ℝ)..x, part e o x r) ≤ x*(e+o) := by
    have hmono := intervalIntegral.integral_mono_on (g := fun _ => e+o) hp.le ha
      intervalIntegrable_const (fun r hr =>
        (mul_le_of_le_one_right (coeff_bounds he ho ⟨hr.1,hr.2.trans hx⟩).1
          (small_kern ⟨hp.le,hx⟩ hr.1 hr.2).2).trans
          (coeff_bounds he ho ⟨hr.1,hr.2.trans hx⟩).2)
    simpa [mul_add] using hmono
  have hlo : -((e+o)*(1-x)*log (1/x)) ≤ ∫ r in x..1, part e o x r := by
    have hi := (hf.intervalIntegrable_of_Icc (μ := volume) hx).const_mul (-((e+o)*(1-x)))
    have hh := intervalIntegral.integral_mono_on hx hi hb (by
      intro r hr
      obtain ⟨hn,hs⟩ := coeff_bounds he ho (show r ∈ unitI from ⟨hp.le.trans hr.1,hr.2⟩)
      have hrp := hp.trans_le hr.1
      have hk := (large_kern ⟨hp.le,hx⟩ hrp hr.2 hr.1).1
      unfold part
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hk hn)
      have hv := mul_le_mul_of_nonneg_right hs (mul_nonneg (sub_nonneg.mpr hx) (inv_nonneg.mpr hrp.le))
      linarith only [hv])
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hp zero_lt_one, neg_mul] at hh
    exact hh
  have hhi : (∫ r in x..1, part e o x r) ≤ (e+o)*(1-x) := by
    have hi := hgi.const_mul ((e+o)*x)
    have hh := intervalIntegral.integral_mono_on hx hb hi (by
      intro r hr
      obtain ⟨hn,hs⟩ := coeff_bounds he ho (show r ∈ unitI from ⟨hp.le.trans hr.1,hr.2⟩)
      have hrp := hp.trans_le hr.1
      have hk := (large_kern ⟨hp.le,hx⟩ hrp hr.2 hr.1).2
      refine (mul_le_mul_of_nonneg_left hk hn).trans ?_
      refine (mul_le_mul_of_nonneg_right hs (show 0 ≤ x/r^2 by positivity)).trans_eq ?_
      ring)
    rw [intervalIntegral.integral_const_mul,ht] at hh
    exact hh.trans_eq (by field_simp)
  rw [← intervalIntegral.integral_add_adjacent_intervals ha hb]
  constructor <;> linarith

theorem D_bound (he : 0 ≤ e) (ho : 0 ≤ o) {y : ℝ} (hy : 8 ≤ y) :
    -((e+o)*(y-1)*log y) ≤ D e o y ∧ D e o y ≤ (e+o)*y := by
  have hp : 0 < y := by linarith
  obtain ⟨hl,hu⟩ := part_interval he ho (inv_pos.mpr hp) (inv_le_one_of_one_le₀ (by linarith))
  rw [one_div, inv_inv] at hl
  unfold D
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left hl hp.le)
    exact le_of_eq (by field_simp)
  · exact (mul_le_mul_of_nonneg_left hu hp.le).trans_eq (mul_comm _ _)

#print axioms D_bound
end M149.Anchored
end
