import CXFourthConverse.Spine.Arithmetic

/-!
One positive integer b encodes the unknown uniform constant. The
comparison has no logarithms, real exponents, or eventual quantifiers.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.PrincipalFourth.Converse

def base (m : ℕ) : ℕ := 2*m^2

def IntegerAt (b m : ℕ) : Prop :=
  (base m + 1)^(m^10) ≤ (base m)^(m^10) * b^(m^6) * primeProduct (m^4)

def IntegerCriterion : Prop := ∃ b : ℕ, 1 ≤ b ∧ ∀ m : ℕ, 1 ≤ m → IntegerAt b m

def threshold (m : ℕ) : ℝ :=
  (m : ℝ)^10 * (Real.log ((base m : ℝ) + 1) - Real.log (base m : ℝ))

private theorem log_window (x : ℝ) (hx : 0 < x) :
    1 / (x + 1) ≤ Real.log (x + 1) - Real.log x ∧
    Real.log (x + 1) - Real.log x ≤ 1 / x := by
  have hp : 0 < x+1 := by positivity
  rw [← Real.log_div hp.ne' hx.ne']
  have hr := div_pos hp hx
  constructor
  · have he : 1 / (x + 1) = 1 - ((x+1)/x)⁻¹ := by
      rw [inv_div]
      field_simp <;> ring
    rw [he]
    exact Real.one_sub_inv_le_log_of_pos hr
  · refine (Real.log_le_sub_one_of_pos hr).trans ?_
    field_simp <;> linarith

theorem threshold_bounds (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ)^8 / 2 - (m : ℝ)^6 / 4 ≤ threshold m ∧
    threshold m ≤ (m : ℝ)^8 / 2 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have he : (base m : ℝ) = 2 * (m : ℝ)^2 := by simp [base]
  unfold threshold
  rw [he]
  obtain ⟨hl, hu⟩ := log_window (2 * (m : ℝ)^2) (by positivity)
  have hp : 0 ≤ (m : ℝ)^10 := by positivity
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hl hp)
    rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 2 * (m : ℝ)^2 + 1)]
    linarith only [show 0 ≤ (m : ℝ)^6 by positivity]
  · refine (mul_le_mul_of_nonneg_left hu hp).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 2 * (m : ℝ)^2)]
    exact le_of_eq (by ring)

private theorem primeProduct_pos (N : ℕ) : 0 < primeProduct N := by
  unfold primeProduct
  apply Finset.prod_pos
  intro p _
  split_ifs with hp
  · exact pow_pos hp.pos _
  · exact Nat.zero_lt_one

theorem integerAt_iff {b m : ℕ} (hb : 1 ≤ b) (hm : 1 ≤ m) :
    IntegerAt b m ↔ threshold m ≤ (m : ℝ)^6 * Real.log (b : ℝ) + logC (m^4) := by
  have hm0 : 0 < m := hm
  have ha : 0 < base m := by unfold base; positivity
  have hb0 : 0 < b := hb
  have hc := primeProduct_pos (m^4)
  have ha' : 0 < (base m : ℝ) := Nat.cast_pos.mpr ha
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb0
  have hc' : (0 : ℝ) < primeProduct (m^4) := Nat.cast_pos.mpr hc
  unfold IntegerAt
  rw [← Nat.cast_le (α := ℝ)]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) hc'.ne', Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow, Nat.cast_pow, threshold, logC]
  constructor <;> intro h <;> linarith only [h]

theorem fourth_iff_integer : FourthRootLower ↔ IntegerCriterion := by
  constructor
  · rintro ⟨K, _, low⟩
    obtain ⟨b, hb⟩ := exists_nat_gt (Real.exp K)
    have hpos : (0 : ℝ) < b := (Real.exp_pos K).trans hb
    have hb1 : 1 ≤ b := Nat.cast_pos.mp hpos
    have hK := Real.log_le_log (Real.exp_pos K) hb.le
    rw [Real.log_exp] at hK
    refine ⟨b, hb1, fun m hm => (integerAt_iff hb1 hm).mpr ?_⟩
    have hh := mul_le_mul_of_nonneg_right hK (show 0 ≤ (m : ℝ)^6 by positivity)
    linarith only [(threshold_bounds m hm).2, low m hm, hh]
  · rintro ⟨b, hb, h⟩
    have hlog := Real.log_nonneg (show (1 : ℝ) ≤ b by exact_mod_cast hb)
    refine ⟨Real.log b + 1/4, by positivity, fun m hm => ?_⟩
    have hh := (integerAt_iff hb hm).mp (h m hm)
    linarith only [(threshold_bounds m hm).1, hh]

end Secondgen.Admission.OddURH.PrincipalFourth.Converse

end
