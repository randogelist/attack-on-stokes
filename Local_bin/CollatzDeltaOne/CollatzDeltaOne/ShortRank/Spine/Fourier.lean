import CollatzDeltaOne.ShortRank.Spine.Decay

/-! Fourier inversion over a product of windows. -/
namespace CollatzDeltaOne.ShortRank
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {l k D : ℕ} [NeZero D]

def coeff (X : Fin k → Fin l → ZMod D) (a : ZMod D) (j : Fin k) : ℂ :=
  (∑ x : Fin l, ZMod.stdAddChar (a * X j x)) / (l : ℂ)

private theorem character_sum (a : ZMod D) (f : Fin k → ZMod D)
    (s : Finset (Fin k)) :
    (∏ j ∈ s, ZMod.stdAddChar (a * f j)) =
      ZMod.stdAddChar (a * ∑ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [prod_insert hj, sum_insert hj, mul_add, AddChar.map_add_eq_mul, ih]

theorem vanish (X : Fin k → Fin l → ZMod D)
    (h : ∀ v : Fin k → Fin l, (∑ j, X j (v j)) ≠ 0) :
    (∑ a : ZMod D, ∏ j : Fin k, coeff X a j) = 0 := by
  classical
  unfold coeff
  simp only [prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
  rw [← sum_div]
  have hr (a : ZMod D) :
      (∏ j : Fin k, ∑ x : Fin l, ZMod.stdAddChar (a * X j x)) =
        ∑ v : Fin k → Fin l, ZMod.stdAddChar (a * ∑ j, X j (v j)) := by
    rw [Fintype.prod_sum (κ := fun _ : Fin k => Fin l)
      (fun j x => ZMod.stdAddChar (a * X j x))]
    exact sum_congr rfl fun v _ => character_sum a (fun j => X j (v j)) univ
  simp_rw [hr]
  rw [sum_comm]
  apply div_eq_zero_iff.mpr
  left
  refine sum_eq_zero fun v _ => ?_
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar D), if_neg (h v)] <;> simp

private theorem error_bound (f : ZMod D → ℂ) (s : Finset (ZMod D)) (c : ℝ)
    (hc : 0 ≤ c) (hb : ∀ a ∈ s, ‖f a‖ ≤ c) (ht : (D : ℝ) * c < 1) :
    ‖∑ a ∈ s, f a‖ < 1 := by
  have hn : s.card ≤ D := by
    simpa only [ZMod.card] using (Finset.card_le_univ s)
  calc
    _ ≤ ∑ a ∈ s, ‖f a‖ := norm_sum_le _ _
    _ ≤ ∑ _a ∈ s, c := sum_le_sum hb
    _ = (s.card : ℝ) * c := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (D : ℝ) * c := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hc
    _ < 1 := ht

theorem inversion (X : Fin k → Fin l → ZMod D)
    (hl : 0 < l) (hk : 0 < k) (hD : D = 3^(161*k))
    (hlo : ∀ a : ZMod D, a * 3 = 0 → ∀ j x, a * X j x = 0)
    (hhi : ∀ a : ZMod D, a * 3 ≠ 0 →
      (∃ j, coeff X a j = 0) ∨ ∀ j, ‖coeff X a j‖ ≤ 1 / (3 : ℝ)^162) :
    ∃ v : Fin k → Fin l, (∑ j, X j (v j)) = 0 := by
  classical
  by_contra! h
  let f := fun a : ZMod D => ∏ j : Fin k, coeff X a j
  let p := fun a : ZMod D => a * 3 = 0
  let s := univ.filter p
  let u := univ.filter (fun a => ¬p a)
  have hlo' : ∑ a ∈ s, f a = (s.card : ℂ) := by
    have hu : ∀ a ∈ s, f a = 1 := by
      intro a ha
      have ha' := hlo a (mem_filter.mp ha).2
      unfold f
      refine prod_eq_one fun j _ => ?_
      unfold coeff
      simp only [ha', AddChar.map_zero_eq_one, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      exact div_self (Nat.cast_ne_zero.mpr hl.ne')
    rw [sum_congr rfl hu, sum_const, nsmul_eq_mul, mul_one]
  have he : ∑ a ∈ s, f a + ∑ a ∈ u, f a = 0 :=
    (sum_filter_add_sum_filter_not univ p f).trans (vanish X h)
  have htotal : (D : ℝ) * ((1 : ℝ) / 3^162)^k < 1 := by
    rw [hD, Nat.cast_pow, Nat.cast_ofNat]
    exact fourier_product_tail k hk
  have hu : ‖∑ a ∈ u, f a‖ < 1 := by
    refine error_bound f u (((1 : ℝ) / 3^162)^k) (by positivity) ?_ htotal
    intro a ha
    rcases hhi a (mem_filter.mp ha).2 with ⟨j,hj⟩ | he'
    · unfold f
      rw [prod_eq_zero (mem_univ j) hj, norm_zero]
      positivity
    · unfold f
      rw [norm_prod]
      exact (prod_le_prod (fun j _ => norm_nonneg _) (fun j _ => he' j)).trans
        (by rw [prod_const, card_univ, Fintype.card_fin])
  have hs : 1 ≤ s.card := card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, zero_mul _⟩⟩
  rw [hlo'] at he
  have hneg : (∑ a ∈ u, f a) = -(s.card : ℂ) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact he
  rw [hneg, norm_neg, Complex.norm_natCast] at hu
  exact (not_lt_of_ge (show (1 : ℝ) ≤ s.card by exact_mod_cast hs)) hu

end
end CollatzDeltaOne.ShortRank
