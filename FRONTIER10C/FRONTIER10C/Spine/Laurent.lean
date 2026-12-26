import FRONTIER10C.Spine.Statements

/-!
The Laurent part of FRONTIER10C. E03 is the only scale input to E05.
A finite product of factors from earlier paths can be absorbed into every
positive real power of a later tail. E06 then uses the unique first term
of a nonempty finite support. No quotient of all sequence germs is used.
-/

set_option autoImplicit false
open Filter Topology
open scoped Classical

namespace FRONTIER10C
noncomputable section

namespace LaurentProof

/-- Only geometric summability of the order-zero terms is needed here. -/
theorem tail_positive {t : ℝ} (ht : 0 < t) (hu : t < 1) (w : Path) (n : ℕ) :
    0 < tail t (w, 0) n := by
  have lower (i : ℕ) : i ≤ marker w i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (marker_strict w (Nat.lt_succ_self i)))
  have hp (l : ℕ) : 0 < scale t (w, 0) (n+l) := by
    simp only [scale, pow_zero, one_mul]
    exact pow_pos ht _
  have hs : Summable (fun l : ℕ => scale t (w, 0) (n+l)) := by
    refine Summable.of_nonneg_of_le (fun l => (hp l).le) ?_
      (summable_geometric_of_lt_one ht.le hu)
    intro l
    simp only [scale, pow_zero, one_mul]
    exact pow_le_pow_of_le_one ht.le hu.le (le_trans (Nat.le_add_left _ _) (lower (n+l)))
  exact hs.tsum_pos (fun l => (hp l).le) 0 (hp 0)

theorem tail_zero (t : ℝ) (w : Path) :
    Tendsto (fun n => tail t (w, 0) n) atTop (𝓝 0) := by
  refine (tendsto_sum_nat_add (scale t (w, 0))).congr' (Eventually.of_forall ?_)
  intro n
  unfold tail
  exact tsum_congr fun l => congrArg (scale t (w, 0)) (Nat.add_comm l n)

theorem mon_positive {t : ℝ} (ht : 0 < t) (hu : t < 1) (a : Expo) (n : ℕ) :
    0 < mon t a n := by
  unfold mon Finsupp.prod
  exact Finset.prod_pos fun w _ => zpow_pos (tail_positive ht hu w n) _

/-- Extend exponents by zeros before dividing the two finite products. -/
theorem mon_div {t : ℝ} (ht : 0 < t) (hu : t < 1) (a b : Expo) (n : ℕ) :
    mon t a n / mon t b n = mon t (a-b) n := by
  let s := a.support ∪ b.support
  have aux (c : Expo) (h : c.support ⊆ s) :
      mon t c n = ∏ w ∈ s, (tail t (w, 0) n) ^ (c w) :=
    Finsupp.prod_of_support_subset c h
      (fun w z => (tail t (w, 0) n) ^ z) (fun _ _ => zpow_zero _)
  have hsub : (a-b).support ⊆ s := by
    intro w hw
    by_contra hn
    have ha := Finsupp.notMem_support_iff.mp
      (show w ∉ a.support from fun h => hn (Finset.mem_union.mpr (.inl h)))
    have hb := Finsupp.notMem_support_iff.mp
      (show w ∉ b.support from fun h => hn (Finset.mem_union.mpr (.inr h)))
    exact (Finsupp.mem_support_iff.mp hw) (by simp only [Finsupp.sub_apply, ha, hb, sub_self])
  rw [aux a Finset.subset_union_left, aux b Finset.subset_union_right,
    aux (a-b) hsub, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl ?_
  intro w _
  simp only [Finsupp.sub_apply, ← Real.rpow_intCast, Int.cast_sub,
    Real.rpow_sub (tail_positive ht hu w n)]

/-- A positive share of the pivot power dominates any single earlier factor. -/
theorem absorb_one (h : E03) {t : ℝ} (ht : 0 < t) (hu : t < 1)
    {u w : Path} (huw : Before u w) (z : ℤ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => (tail t (w,0) n) ^ r * (tail t (u,0) n) ^ z)
      atTop (𝓝 0) := by
  by_cases hz : 0 ≤ (z : ℝ)
  · have hh := ((tail_zero t w).rpow_const_nhds_zero hr).mul
      ((tail_zero t u).rpow_const (p := (z : ℝ)) (.inr hz))
    simpa only [Real.rpow_intCast, zero_mul] using hh
  · have hq : 0 < -(z : ℝ) / r := div_pos (neg_pos.mpr (lt_of_not_ge hz)) hr
    have hh := (h t ht hu u w huw _ hq).rpow_const_nhds_zero hr
    refine hh.congr' (Eventually.of_forall ?_)
    intro n
    have hp := tail_positive ht hu u n
    have hw := tail_positive ht hu w n
    rw [Real.div_rpow hw.le (Real.rpow_nonneg hp.le (-(z : ℝ) / r)) r,
        ← Real.rpow_mul hp.le, div_mul_cancel₀ _ hr.ne',
        Real.rpow_neg hp.le, Real.rpow_intCast, div_inv_eq_mul]

/-- At each insertion split the available exponent into two positive shares. -/
theorem absorb_prod (h : E03) {t : ℝ} (ht : 0 < t) (hu : t < 1)
    (w : Path) (c : Expo) (s : Finset Path) (hs : ∀ u ∈ s, Before u w)
    (r : ℝ) (hr : 0 < r) :
    Tendsto (fun n => (tail t (w,0) n) ^ r * ∏ u ∈ s, (tail t (u,0) n) ^ (c u))
      atTop (𝓝 0) := by
  induction s using Finset.induction_on generalizing r with
  | empty => simpa only [Finset.prod_empty, mul_one] using
      (tail_zero t w).rpow_const_nhds_zero hr
  | @insert u s hu' ih =>
    have hs' : ∀ v ∈ s, Before v w := fun v hv => hs v (Finset.mem_insert_of_mem hv)
    have hrest : Tendsto (fun n => (tail t (w,0) n) ^ (r/2) *
        ∏ v ∈ s, (tail t (v,0) n) ^ (c v)) atTop (𝓝 0) := by
      apply ih <;> first | exact hs' | exact half_pos hr
    have hh := (absorb_one h ht hu (hs u (Finset.mem_insert_self _ _)) (c u)
      (half_pos hr)).mul hrest
    rw [mul_zero] at hh
    refine hh.congr' (Eventually.of_forall ?_)
    intro n
    change _ = (tail t (w,0) n) ^ r * ∏ v ∈ insert u s, (tail t (v,0) n) ^ (c v)
    rw [Finset.prod_insert hu', mul_mul_mul_comm,
      ← Real.rpow_add (tail_positive ht hu w n), add_halves]

theorem decay (h : E03) {t : ℝ} (ht : 0 < t) (hu : t < 1)
    {a b : Expo} (hab : Smaller b a) :
    Tendsto (fun n => mon t a n / mon t b n) atTop (𝓝 0) := by
  obtain ⟨w, hw, hrest⟩ := hab
  let c : Expo := a-b
  have hp : 0 < c w := by
    change 0 < (a-b) w
    rw [Finsupp.sub_apply]
    exact sub_pos.mpr hw
  have hm : w ∈ c.support := Finsupp.mem_support_iff.mpr hp.ne'
  have hs : ∀ u ∈ c.support.erase w, Before u w := by
    intro u hu'
    obtain ⟨hne, hum⟩ := Finset.mem_erase.mp hu'
    rcases before_or_eq_or_before u w with hlt | heq | hgt
    · exact hlt
    · exact False.elim (hne heq)
    · apply False.elim
      apply Finsupp.mem_support_iff.mp hum
      change (a-b) u = 0
      rw [Finsupp.sub_apply, hrest u hgt, sub_self]
  have hh := absorb_prod h ht hu w c _ hs (c w : ℝ) (by exact_mod_cast hp)
  refine hh.congr' (Eventually.of_forall ?_)
  intro n
  change _ = mon t a n / mon t b n
  rw [mon_div ht hu, Real.rpow_intCast]
  change _ = ∏ u ∈ c.support, (tail t (u,0) n) ^ (c u)
  exact Finset.mul_prod_erase _ (fun u => (tail t (u,0) n) ^ (c u)) hm


/-- The same finite selection works for the last path and the first monomial. -/
theorem finite_first {α : Type} (R : α → α → Prop)
    (total : ∀ a b, R a b ∨ a = b ∨ R b a)
    (tr : ∀ {a b c}, R a b → R b c → R a c)
    (s : Finset α) (hs : s.Nonempty) :
    ∃ a ∈ s, ∀ b ∈ s, b ≠ a → R a b := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a s ha ih =>
    by_cases hn : s.Nonempty
    · obtain ⟨m, hm, hmin⟩ := ih hn
      rcases total a m with h | h | h
      · refine ⟨a, Finset.mem_insert_self _ _, ?_⟩
        intro b hb hne
        have hbs := (Finset.mem_insert.mp hb).resolve_left hne
        by_cases he : b = m
        · subst b
          exact h
        · exact tr h (hmin b hbs he)
      · subst m
        exact False.elim (ha hm)
      · refine ⟨m, Finset.mem_insert.mpr (.inr hm), ?_⟩
        intro b hb hne
        rcases Finset.mem_insert.mp hb with he | hbs
        · subst b
          exact h
        · exact hmin b hbs hne
    · refine ⟨a, Finset.mem_insert_self _ _, ?_⟩
      intro b hb hne
      exact False.elim (hn ⟨b, (Finset.mem_insert.mp hb).resolve_left hne⟩)

theorem smaller_total (a b : Expo) : Smaller a b ∨ a = b ∨ Smaller b a := by
  by_cases he : a = b
  · exact .inr (.inl he)
  have ht (u v : Path) : Before v u ∨ u = v ∨ Before u v := by
    rcases before_or_eq_or_before v u with hv | hv | hv
    · exact .inl hv
    · exact .inr (.inl hv.symm)
    · exact .inr (.inr hv)
  obtain ⟨w, hw, hmax⟩ := finite_first (fun u v => Before v u) ht
    (fun h₁ h₂ => before_trans h₂ h₁) (a-b).support
    (Finsupp.support_nonempty_iff.mpr (sub_ne_zero.mpr he))
  have hneq : a w ≠ b w := by
    have hn := Finsupp.mem_support_iff.mp hw
    rw [Finsupp.sub_apply] at hn
    exact sub_ne_zero.mp hn
  have above (u : Path) (hu : Before w u) : a u = b u := by
    by_contra hn
    have hum : u ∈ (a-b).support := Finsupp.mem_support_iff.mpr (by
      rw [Finsupp.sub_apply]
      exact sub_ne_zero.mpr hn)
    have hne : u ≠ w := by
      intro heq
      subst u
      exact before_irrefl w hu
    exact before_irrefl w (before_trans hu (hmax u hum hne))
  rcases lt_or_gt_of_ne hneq with hlt | hgt
  · exact .inl ⟨w, hlt, above⟩
  · exact .inr (.inr ⟨w, hgt, fun u hu => (above u hu).symm⟩)

theorem smaller_trans {a b c : Expo} (hab : Smaller a b) (hbc : Smaller b c) :
    Smaller a c := by
  obtain ⟨w, hw, h₁⟩ := hab
  obtain ⟨v, hv, h₂⟩ := hbc
  rcases before_or_eq_or_before w v with h | h | h
  · refine ⟨v, ?_, fun u hu => (h₁ u (before_trans h hu)).trans (h₂ u hu)⟩
    rw [h₁ v h]
    exact hv
  · subst v
    exact ⟨w, lt_trans hw hv, fun u hu => (h₁ u hu).trans (h₂ u hu)⟩
  · refine ⟨w, ?_, fun u hu => (h₁ u hu).trans (h₂ u (before_trans h hu))⟩
    rw [← h₂ w h]
    exact hw

theorem unique_lead (f : Laurent) (hf : f ≠ 0) : ∃! a : Expo, Leads f a := by
  obtain ⟨a, ha, hmin⟩ := finite_first Smaller smaller_total smaller_trans f.support
    (Finsupp.support_nonempty_iff.mpr hf)
  have h : Leads f a :=
    ⟨Finsupp.mem_support_iff.mp ha, fun b hb => hmin b (Finsupp.mem_support_iff.mpr hb)⟩
  refine ⟨a, h, ?_⟩
  intro b hb
  by_contra ne
  obtain ⟨w, hw, _⟩ := smaller_trans (h.2 b hb.1 ne) (hb.2 a h.1 (Ne.symm ne))
  exact lt_irrefl _ hw

theorem normalized (h : E05) {t : ℝ} (ht : 0 < t) (hu : t < 1)
    {f : Laurent} {a : Expo} (ha : Leads f a) :
    Tendsto (fun n => laur t f n / mon t a n) atTop (𝓝 (f a)) := by
  have lim (b : Expo) (hb : b ∈ f.support) :
      Tendsto (fun n => f b * mon t b n / mon t a n) atTop
        (𝓝 (if b = a then f a else 0)) := by
    by_cases he : b = a
    · subst b
      rw [if_pos rfl]
      refine tendsto_const_nhds.congr' (Eventually.of_forall ?_)
      intro n
      change f a = f a * mon t a n / mon t a n
      rw [mul_div_assoc, div_self (mon_positive ht hu a n).ne', mul_one]
    · rw [if_neg he]
      have hh := (h t ht hu b a).mpr (ha.2 b (Finsupp.mem_support_iff.mp hb) he)
      simpa only [mul_div_assoc, mul_zero] using hh.const_mul (f b)
  have hh := tendsto_finsetSum
    (f := fun b n => f b * mon t b n / mon t a n)
    (a := fun b => if b = a then f a else 0) f.support lim
  have he : (∑ b ∈ f.support, if b = a then f a else 0) = f a := by
    rw [Finset.sum_eq_single a]
    · exact if_pos rfl
    · intro b _ hne
      exact if_neg hne
    · intro hn
      exact False.elim (hn (Finsupp.mem_support_iff.mpr ha.1))
  rw [he] at hh
  simpa only [laur, Finsupp.sum, Finset.sum_div] using hh

end LaurentProof

open LaurentProof

theorem laurent_e05 (h : E03) : E05 := by
  intro t ht hu a b
  refine ⟨?_, decay h ht hu⟩
  intro lim
  have impossible (hh : Tendsto (fun n => mon t a n / mon t b n)
      atTop (𝓝 0)) (hr : Tendsto (fun n => mon t b n / mon t a n)
      atTop (𝓝 0)) : False := by
    have hzero : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
      have prod := hh.mul hr
      rw [mul_zero] at prod
      refine prod.congr' (Eventually.of_forall ?_)
      intro n
      rw [div_mul_div_comm, mul_comm (mon t b n),
        div_self (mul_pos (mon_positive ht hu a n) (mon_positive ht hu b n)).ne']
    exact zero_ne_one (tendsto_nhds_unique hzero tendsto_const_nhds)
  rcases smaller_total b a with hlt | he | hgt
  · exact hlt
  · subst b
    exact False.elim (impossible lim lim)
  · exact False.elim (impossible lim (decay h ht hu hgt))

theorem laurent_e06 (h : E05) : E06 := by
  refine ⟨unique_lead, ?_⟩
  intro t ht hu f g a b ha hb
  have lim := (normalized h ht hu ha).div (normalized h ht hu hb) hb.1
  refine lim.congr' (Eventually.of_forall ?_)
  intro n
  change (laur t f n / mon t a n) / (laur t g n / mon t b n) =
    (laur t f n / laur t g n) / mon t (a-b) n
  rw [← mon_div ht hu, div_div_div_comm]

end
end FRONTIER10C
