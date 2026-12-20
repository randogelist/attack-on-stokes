import AttackOnTPC.RHTPC.Spine.MellinRates

/-!
# Separating the real and shifted Mellin centers

The pole set can be restricted to the open half-plane Re s > 1/2.
We only use finiteness inside closed disks strictly within that half-plane.
The initial pole need not have maximal real part.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnTPC.RHTPC

private theorem nearest_in_pole_disk {Z : Set ℂ} {c : ℂ} {q : ℝ}
    (hf : {z : ℂ | z ∈ Z ∧ ‖c - z‖ ≤ q}.Finite)
    (hn : ∃ z ∈ Z, ‖c - z‖ ≤ q) :
    ∃ w ∈ Z, ‖c - w‖ ≤ q ∧ ∀ z ∈ Z, ‖c - w‖ ≤ ‖c - z‖ := by
  classical
  have hs : ∀ z : ℂ, z ∈ hf.toFinset ↔ z ∈ Z ∧ ‖c - z‖ ≤ q := by
    intro z
    simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  obtain ⟨v,hv,hq⟩ := hn
  have hne : hf.toFinset.Nonempty := ⟨v, (hs v).mpr ⟨hv,hq⟩⟩
  obtain ⟨w,hw,hmin⟩ := Finset.exists_min_image hf.toFinset (fun z => ‖c - z‖) hne
  obtain ⟨hwZ,hwq⟩ := (hs w).mp hw
  refine ⟨w,hwZ,hwq,?_⟩
  intro z hz
  by_cases h : ‖c - z‖ ≤ q
  · exact hmin z ((hs z).mpr ⟨hz,h⟩)
  · exact hwq.trans (lt_of_not_ge h).le

private theorem pole_horizontal_lt_norm (a : ℝ) (z : ℂ) (hi : z.im ≠ 0) :
    a - z.re < ‖(a : ℂ) - z‖ := by
  have he : ‖(a : ℂ) - z‖ ^ 2 = (a - z.re)^2 + z.im^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im]
    ring
  apply lt_of_not_ge
  intro h
  have hsq := pow_le_pow_left₀ (norm_nonneg ((a : ℂ) - z)) h 2
  linarith only [hsq,he,sq_pos_of_ne_zero hi]

/-- A pole at least as far right as the initial pole has horizontal distance
strictly below a pole-free radius at the real center. -/
theorem exists_pole_geometry {Z : Set ℂ} {a : ℝ} {ρ₀ : ℂ}
    (ha : 1 < a) (hz : ρ₀ ∈ Z) (hb : 1/2 < ρ₀.re)
    (hu : ∀ z ∈ Z, z.re ≤ 1) (hi : ∀ z ∈ Z, z.im ≠ 0)
    (hf : ∀ r : ℝ, r < a - 1/2 → {z : ℂ | z ∈ Z ∧ ‖(a : ℂ) - z‖ ≤ r}.Finite) :
    ∃ (ρ : ℂ) (R : ℝ), ρ ∈ Z ∧ ρ₀.re ≤ ρ.re ∧ 0 < a - ρ.re ∧
      a - ρ.re < R ∧ R < a - 1/2 ∧ ∀ z ∈ Z, R < ‖(a : ℂ) - z‖ := by
  obtain ⟨q,hq,hq'⟩ := exists_between (show a - ρ₀.re < a - 1/2 by linarith only [hb])
  by_cases hn : ∃ z ∈ Z, ‖(a : ℂ) - z‖ ≤ q
  · obtain ⟨w,hw,hwq,hmin⟩ := nearest_in_pole_disk (hf q hq') hn
    obtain ⟨ρ,hρ,hβ,hwρ⟩ : ∃ ρ ∈ Z, ρ₀.re ≤ ρ.re ∧ w.re ≤ ρ.re := by
      rcases le_total ρ₀.re w.re with h | h
      · exact ⟨w,hw,h,le_rfl⟩
      · exact ⟨ρ₀,hz,le_rfl,h⟩
    have hgap := (sub_le_sub_left hwρ a).trans_lt (pole_horizontal_lt_norm a w (hi w hw))
    obtain ⟨R,hR,hRw⟩ := exists_between hgap
    exact ⟨ρ,R,hρ,hβ,sub_pos.mpr ((hu ρ hρ).trans_lt ha),hR,
      (hRw.trans_le hwq).trans hq',fun z hz' => hRw.trans_le (hmin z hz')⟩
  · exact ⟨ρ₀,q,hz,le_rfl,sub_pos.mpr ((hu ρ₀ hz).trans_lt ha),hq,hq',
      fun z hz' => lt_of_not_ge fun h => hn ⟨z,hz',h⟩⟩

/-- The shifted coordinate of the selected pole is the real number r. -/
theorem shifted_pole_coordinate (a : ℝ) (ρ : ℂ) :
    (a : ℂ) + (ρ.im : ℂ) * Complex.I - ρ = ((a - ρ.re : ℝ) : ℂ) := by
  apply Complex.ext <;> simp

/-- A circle strictly outside r, with a pole-free annulus up to and
including that circle. Other poles of modulus exactly r are allowed. -/
theorem exists_pole_annulus {Z : Set ℂ} {s : ℂ} {r b : ℝ}
    (hr : r < b)
    (hf : ∀ q : ℝ, q < b → {z : ℂ | z ∈ Z ∧ ‖s - z‖ ≤ q}.Finite) :
    ∃ R : ℝ, r < R ∧ R < b ∧ ∀ z ∈ Z, r < ‖s - z‖ → R < ‖s - z‖ := by
  obtain ⟨q,hq,hq'⟩ := exists_between hr
  let W := {z : ℂ | z ∈ Z ∧ r < ‖s - z‖}
  have hW : {z : ℂ | z ∈ W ∧ ‖s - z‖ ≤ q}.Finite :=
    (hf q hq').subset fun _ h => ⟨h.1.1,h.2⟩
  by_cases hn : ∃ z ∈ W, ‖s - z‖ ≤ q
  · obtain ⟨w,hw,hwq,hmin⟩ := nearest_in_pole_disk hW hn
    obtain ⟨R,hR,hRw⟩ := exists_between (show r < ‖s - w‖ from hw.2)
    exact ⟨R,hR,(hRw.trans_le hwq).trans hq',
      fun z hz h => hRw.trans_le (hmin z ⟨hz,h⟩)⟩
  · exact ⟨q,hq,hq',fun z hz h => lt_of_not_ge fun h' => hn ⟨z,⟨hz,h⟩,h'⟩⟩

end AttackOnTPC.RHTPC
