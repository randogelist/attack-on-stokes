import FRONTIER10C.Spine.Tails

/-! E08. Order the finitely many active variables by their actual tails. -/
set_option autoImplicit false
open Filter Topology
namespace FRONTIER10C
namespace Dominance
noncomputable section

abbrev Label := Coord × Point
def A (x : Label) (n : ℕ) := scale x.2.val x.1 n
def R (x : Label) (n : ℕ) := tail x.2.val x.1 n
def Beats (x y : Label) : Prop :=
  Tendsto (fun n => R y n / R x n) atTop (𝓝 0)

theorem pos (x : Label) (n : ℕ) : 0 < R x n :=
  tails_pos _ x.2.property.1 x.2.property.2.1 _ _

theorem apos (x : Label) (n : ℕ) : 0 < A x n :=
  tails_scale_pos _ x.2.property.1 _ _

theorem transfer {x y : Label}
    (h : Tendsto (fun n => A y n / A x n) atTop (𝓝 0)) : Beats x y := by
  have ha (z : Label) : Tendsto (fun n => R z n / A z n) atTop (𝓝 1) :=
    (tails_E02 _ z.2.property.1 z.2.property.2.1 _).2
  have hlim := ((ha y).div (ha x) one_ne_zero).mul h
  rw [mul_zero] at hlim
  apply hlim.congr'
  filter_upwards with n
  change ((R y n / A y n) / (R x n / A x n)) * (A y n / A x n) = R y n / R x n
  have h₁ := (apos x n).ne'
  have h₂ := (apos y n).ne'
  have h₃ := (pos x n).ne'
  field_simp <;> ring

theorem trans {x y z : Label} (h : Beats x y) (k : Beats y z) : Beats x z := by
  unfold Beats at *
  have hl := k.mul h
  rw [mul_zero] at hl
  apply hl.congr'
  filter_upwards with n
  have hy := (pos y n).ne'
  have hx := (pos x n).ne'
  field_simp <;> ring

/-- A fixed exponential rate absorbs all Euler weights on the smaller tail. -/
theorem geometric (x y : Label) (r : ℝ) (hr : y.2.val < r)
    (hl : ∀ᶠ n in atTop, r ^ marker y.1.1 n ≤ x.2.val ^ marker x.1.1 n) :
    Beats x y := by
  apply transfer
  have hy := y.2.property.1
  have hx := x.2.property.1
  have hr0 : 0 < r := hy.trans hr
  have hn : ‖y.2.val / r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (div_pos hy hr0), div_lt_one hr0]
    exact hr
  have hb : Tendsto (fun n : ℕ => (marker y.1.1 n : ℝ) ^ y.1.2 *
      (y.2.val / r) ^ marker y.1.1 n) atTop (𝓝 0) :=
    (summable_pow_mul_geometric_of_norm_lt_one y.1.2 hn).tendsto_atTop_zero.comp
      (marker_strict y.1.1).tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
  · exact Eventually.of_forall fun n => (div_pos (apos y n) (apos x n)).le
  · filter_upwards [hl] with n hn'
    have h1 : (1 : ℝ) ≤ (marker x.1.1 n : ℝ) := by
      exact_mod_cast (show 1 ≤ marker x.1.1 n from marker_pos x.1.1 n)
    have hc : r ^ marker y.1.1 n ≤ A x n :=
      hn'.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1))
    rw [div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_left (apos y n).le (by positivity) hc

theorem earlier (x y : Label) (h : Before x.1.1 y.1.1) : Beats x y := by
  let r := (1 + y.2.val) / 2
  have hy := y.2.property.2.1
  have hr : y.2.val < r := by unfold r; linarith
  have hr1 : r < 1 := by unfold r; linarith
  have hr0 := y.2.property.1.trans hr
  apply geometric x y r hr
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).eventually
    (gt_mem_nhds x.2.property.1)).exists
  change r ^ k < x.2.val at hk
  obtain ⟨N, hN⟩ := before_eventually h
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop N] with n hn hn'
  have htwo (m : ℕ) : m < (2 : ℕ) ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ]; omega
  have he := (Nat.mul_le_mul_right (marker x.1.1 n)
    (hn.trans ((htwo n).le.trans (Nat.le_succ _)))).trans (hN n hn')
  exact (pow_le_pow_of_le_one hr0.le hr1.le he).trans
    (by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (le_of_lt hk) _)

theorem higher (w : Path) (t : Point) {a b : ℕ} (h : b < a) :
    Beats ((w,a),t) ((w,b),t) := by
  apply transfer
  have hm : Tendsto (fun n => (marker w n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (marker_strict w).tendsto_atTop
  have hlim := (tendsto_inv_atTop_zero.comp hm).pow (a-b)
  rw [zero_pow (by omega : a-b ≠ 0)] at hlim
  apply hlim.congr'
  filter_upwards with n
  have ht := t.property.1.ne'
  have hn : (marker w n : ℝ) ≠ 0 := by exact_mod_cast (marker_pos w n).ne'
  change ((marker w n : ℝ)⁻¹) ^ (a-b) =
    ((marker w n : ℝ)^b * t.val ^ marker w n) /
      ((marker w n : ℝ)^a * t.val ^ marker w n)
  rw [mul_div_mul_right _ _ (pow_ne_zero _ ht), inv_pow,
    pow_sub₀ _ hn h.le, ← div_eq_mul_inv, inv_div]

theorem pair {x y : Label} (hne : x ≠ y) : Beats x y ∨ Beats y x := by
  rcases x with ⟨⟨w,a⟩,t⟩
  rcases y with ⟨⟨v,b⟩,u⟩
  rcases before_or_eq_or_before w v with h | h | h
  · exact Or.inl (earlier _ _ h)
  · subst v
    rcases lt_trichotomy t.val u.val with htu | htu | htu
    · exact Or.inr (geometric _ _ u.val htu (Eventually.of_forall fun _ => le_rfl))
    · have h : t = u := Subtype.ext htu
      subst u
      rcases lt_trichotomy a b with hab | hab | hab
      · exact Or.inr (higher _ _ hab)
      · exact False.elim (hne (by rw [hab]))
      · exact Or.inl (higher _ _ hab)
    · exact Or.inl (geometric _ _ t.val htu (Eventually.of_forall fun _ => le_rfl))
  · exact Or.inr (earlier _ _ h)

theorem leader {s : ℕ} (u : Fin s → Label) (hu : Function.Injective u)
    (S : Finset (Fin s)) (hne : S.Nonempty) :
    ∃ i ∈ S, ∀ j ∈ S, j ≠ i → Beats (u i) (u j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hne
  | @insert a S ha ih =>
    by_cases h : S.Nonempty
    · obtain ⟨i, hi, hbest⟩ := ih h
      have hn : u a ≠ u i := fun e => ha (by rw [hu e]; exact hi)
      rcases pair hn with hnew | hold
      · refine ⟨a, Finset.mem_insert_self _ _, fun j hj hj' => ?_⟩
        have hjS := (Finset.mem_insert.mp hj).resolve_left hj'
        by_cases he : j = i
        · rw [he]; exact hnew
        · exact trans hnew (hbest j hjS he)
      · refine ⟨i, Finset.mem_insert_of_mem hi, fun j hj hj' => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hold
        · exact hbest _ hj hj'
    · have e := Finset.not_nonempty_iff_eq_empty.mp h
      subst S
      exact ⟨a, by simp, by simp⟩

end
end Dominance
end FRONTIER10C
