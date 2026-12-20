import FRONTIER_PRIME.Spine.Kummer

/-! The logarithmic integral over the shifted window has length factor mX.
The degree lower bound removes m and leaves the split scale. -/

set_option autoImplicit false

noncomputable section
namespace FrontierPrime.ES

def liWindow (X m : ℕ) : ℝ :=
  ∫ t in (((m * X + 1 : ℕ) : ℝ))..(((m * (2 * X) + 1 : ℕ) : ℝ)), (Real.log t)⁻¹

private theorem liWindow_le {X m : ℕ} (hX : 1 ≤ X) (hl : 4 ≤ Real.log (X : ℝ))
    (hm : 2 ≤ m) :
    liWindow X m ≤ (Real.log (X : ℝ))⁻¹ * ((m : ℝ) * (X : ℝ)) := by
  let a := ((m * X + 1 : ℕ) : ℝ)
  let b := ((m * (2 * X) + 1 : ℕ) : ℝ)
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr hX
  have hlog : 0 < Real.log (X : ℝ) := by linarith
  have hxa : (X : ℝ) ≤ a := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    refine (le_mul_of_one_le_left hx.le hm1).trans ?_
    dsimp only [a]
    push_cast
    linarith
  have hw : b - a = (m : ℝ) * (X : ℝ) := by
    dsimp only [a, b]
    push_cast
    ring
  have hab : a ≤ b := sub_nonneg.mp (by rw [hw]; positivity)
  have hi : ‖liWindow X m‖ ≤ (Real.log (X : ℝ))⁻¹ * |b - a| := by
    unfold liWindow
    refine intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a) (b := b) (f := fun t : ℝ => (Real.log t)⁻¹) ?_
    intro t ht
    rw [Set.uIoc_of_le hab] at ht
    have hlt : Real.log (X : ℝ) ≤ Real.log t :=
      Real.log_le_log hx (hxa.trans (Set.mem_Ioc.mp ht).1.le)
    have htpos : 0 < Real.log t := hlog.trans_le hlt
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr htpos)]
    simpa only [one_div] using one_div_le_one_div_of_le hlog hlt
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab), hw] at hi
  exact (le_abs_self _).trans hi

theorem center_bound {X m D : ℕ} (hX : 1 ≤ X) (hl : 4 ≤ Real.log (X : ℝ))
    (hm : 2 ≤ m) (hD : m * m.totient ≤ 2 * D) :
    liWindow X m / (D : ℝ) ≤ 2 * splitScale X m := by
  have hm0 : 0 < m := by omega
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm0
  have ht : 0 < (m.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm0)
  have hlog : 0 < Real.log (X : ℝ) := by linarith
  have hD' : (m : ℝ) * (m.totient : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast hD
  have hd : 0 < (D : ℝ) := by linarith [mul_pos hm' ht]
  calc
    _ ≤ (Real.log (X : ℝ))⁻¹ * ((m : ℝ) * (X : ℝ)) / (D : ℝ) :=
      div_le_div_of_nonneg_right (liWindow_le hX hl hm) hd.le
    _ = ((m : ℝ) * (m.totient : ℝ) / (D : ℝ)) * splitScale X m := by
      unfold splitScale
      field_simp <;> ring
    _ ≤ 2 * splitScale X m :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mpr hD') (by unfold splitScale; positivity)

end FrontierPrime.ES
end
