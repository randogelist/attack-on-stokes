import main

/-! A consequence of the sharp supporting lines and the exact odd scaling law. -/

namespace SteklovOdd

open Set OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

/-- The extension by zero and one is strictly concave, including chords
with an endpoint at the empty or the full fraction. -/
theorem oddCosRecip_strictConcave_closed :
    StrictConcaveOn ℝ (Icc 0 1) oddCosRecip := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  simp only [smul_eq_mul]
  have hxz : x ≠ a * x + b * y := by
    intro he
    apply hxy
    apply mul_left_cancel₀ hb.ne'
    have hh : (a + b) * x = 1 * x := congrArg (fun t : ℝ => t * x) hab
    linarith only [he, hh]
  have hz : a * x + b * y ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · rcases hx.1.eq_or_lt with he | hp
      · have hp : 0 < y := hy.1.lt_of_ne (fun h => hxy (he.symm.trans h))
        exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le hx.1) (mul_pos hb hp)
      · exact add_pos_of_pos_of_nonneg (mul_pos ha hp) (mul_nonneg hb.le hy.1)
    · rcases hx.2.eq_or_lt with he | hp
      · have hp : y < 1 := hy.2.lt_of_ne (fun h => hxy (he.trans h.symm))
        linarith only [mul_lt_mul_of_pos_left hp hb, mul_le_mul_of_nonneg_left hx.2 ha.le, hab]
      · linarith only [mul_lt_mul_of_pos_left hp ha, mul_le_mul_of_nonneg_left hy.2 hb.le, hab]
  obtain ⟨d, s, hd, hs, touch, major⟩ := wx_positive_support hz
  have hxlt : oddCosRecip x < d + s * x := by
    apply (major x hx).lt_of_ne
    intro ex
    exact hxz (oddCosRecip_contact_unique hd hs major hx ⟨hz.1.le, hz.2.le⟩ ex touch.symm)
  calc
    _ < a * (d + s * x) + b * (d + s * y) :=
      add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxlt ha)
        (mul_le_mul_of_nonneg_left (major y hy) hb.le)
    _ = (a + b) * d + s * (a * x + b * y) := by ring
    _ = _ := by rw [hab, one_mul, touch]

/-- Every odd sharp reciprocal, normalized by the number of opposite arc
pairs, has the same strictly concave dependence on the occupied fraction. -/
theorem odd_normalized_reciprocal_strictConcave {k r : ℕ}
    (ho : Odd k) (hr : k + 1 = 2 * r) :
    StrictConcaveOn ℝ (Ioo 0 1)
      (fun α => (r : ℝ) / steklovEig k (symArcs α (k + 1))) := by
  refine (oddCosRecip_strictConcave_closed.subset Ioo_subset_Icc_self (convex_Ioo 0 1)).congr ?_
  intro α ha
  have hn : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  change oddCosRecip α = (r : ℝ) / steklovEig k (symArcs α (k + 1))
  rw [oddCosRecip_interior ha, (sharp_scaling_of_sun sun_first_full.1 ho hr ha).1,
    symmetric_first_eq_oddCosInf ha, div_mul_eq_div_div, div_self hn, one_div]

#print axioms oddCosRecip_strictConcave_closed
#print axioms odd_normalized_reciprocal_strictConcave

end SteklovOdd
