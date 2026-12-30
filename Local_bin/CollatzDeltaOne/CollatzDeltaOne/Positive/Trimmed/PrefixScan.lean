import CollatzDeltaOne.Spine.Witness

/-!
The executable part uses the ordinary map C. The time bound includes time
zero. The accumulator is c times the number of hits. The only change
on a hit is one addition. No prefix multiplication is evaluated in scan.
When X < c the start 1 already certifies all nonempty prefixes.
-/
namespace CollatzDeltaOne.Positive.Trimmed.Prefix
open Filter
set_option autoImplicit false

def within : ℕ → ℕ → Bool
  | 0, n => decide (n = 1)
  | t+1, n => decide (n = 1) || within t (CollatzDensity.C n)

theorem within_iff (t n : ℕ) :
    within t n = true ↔ ∃ k ≤ t, CollatzDensity.ordinaryOrbit k n = 1 := by
  induction t generalizing n with
  | zero =>
    simp only [within, decide_eq_true_eq]
    constructor
    · exact fun h => ⟨0, le_rfl, h⟩
    · rintro ⟨k, hk, h⟩
      have he : k = 0 := Nat.eq_zero_of_le_zero hk
      subst k
      exact h
  | succ t ih =>
    simp only [within, Bool.or_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (h | ⟨k, hk, h⟩)
      · exact ⟨0, Nat.zero_le _, h⟩
      · exact ⟨k+1, Nat.succ_le_succ hk,
          (CollatzDensity.ordinaryOrbit_add k 1 n).trans h⟩
    · rintro ⟨k, hk, h⟩
      cases k with
      | zero => exact Or.inl h
      | succ k =>
        exact Or.inr ⟨k, Nat.le_of_succ_le_succ hk,
          (CollatzDensity.ordinaryOrbit_add k 1 n).symm.trans h⟩

private theorem as_filter (y t : ℕ) :
    witnessed y t = (Finset.Icc 1 y).filter (fun n => within t n = true) := by
  ext n
  simp only [mem_witnessed, Finset.mem_filter, within_iff, Finset.mem_range,
    Nat.lt_succ_iff]

theorem card_next (y t : ℕ) :
    (witnessed (y+1) t).card =
      if within t (y+1) = true then (witnessed y t).card + 1
      else (witnessed y t).card := by
  have he : Finset.Icc 1 (y+1) = insert (y+1) (Finset.Icc 1 y) := by
    ext z
    simp only [Finset.mem_insert, Finset.mem_Icc]
    constructor
    · rintro ⟨hl,hu⟩
      rcases lt_or_eq_of_le hu with h | h
      · exact Or.inr ⟨hl, Nat.le_of_lt_succ h⟩
      · exact Or.inl h
    · rintro (rfl | ⟨hl,hu⟩)
      · exact ⟨Nat.succ_pos _, le_rfl⟩
      · exact ⟨hl, hu.trans (Nat.le_succ _)⟩
  have hn : y+1 ∉ (Finset.Icc 1 y).filter (fun n => within t n = true) := by
    intro h
    exact (Nat.not_succ_le_self y) (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2
  rw [as_filter (y+1) t, as_filter y t, he, Finset.filter_insert]
  by_cases hh : within t (y+1) = true
  · simp only [if_pos hh, Finset.card_insert_of_notMem hn]
  · simp only [if_neg hh]

private theorem credit_next (c y t : ℕ) :
    c * (witnessed (y+1) t).card =
      if within t (y+1) = true then c * (witnessed y t).card + c
      else c * (witnessed y t).card := by
  rw [card_next]
  by_cases hh : within t (y+1) = true
  · simpa only [if_pos hh] using Nat.mul_succ c (witnessed y t).card
  · simp only [if_neg hh]

private def scan (c t : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | r+1, y, credit =>
    let nextCredit := if within t (y+1) = true then credit+c else credit
    decide (y+1 < nextCredit) && scan c t r (y+1) nextCredit

/-- All positive prefixes through X, at one common time T. -/
def check (c X T : ℕ) : Bool := decide (X < c) || scan c T X 0 0

-- Endpoints, strict comparison and an accepted prefix with a later hit.
example : check 0 0 0 = true := by decide
example : check 2 1 0 = true := by decide
example : check 2 2 0 = false := by decide
example : check 2 3 1 = true ∧ within 1 3 = false ∧ within 7 3 = true := by decide

theorem next_prefix (P : ℕ → Prop) (y r : ℕ) :
    (P (y+1) ∧ ∀ z : ℕ, y+1 < z → z ≤ y+1+r → P z) ↔
      ∀ z : ℕ, y < z → z ≤ y+(r+1) → P z := by
  have he : y+1+r = y+(r+1) := Nat.succ_add y r
  rw [he]
  constructor
  · rintro ⟨hfirst, hrest⟩ z hz hu
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hz) with h | h
    · exact hrest z h hu
    · exact h ▸ hfirst
  · intro h
    exact ⟨h (y+1) (Nat.lt_succ_self y) (Nat.succ_le_succ (Nat.le_add_right y r)),
      fun z hz hu => h z ((Nat.lt_succ_self y).trans hz) hu⟩

private theorem scan_iff (c t r y : ℕ) :
    scan c t r y (c * (witnessed y t).card) = true ↔
      ∀ z : ℕ, y < z → z ≤ y+r → z < c * (witnessed z t).card := by
  induction r generalizing y with
  | zero =>
    exact ⟨fun _ z hz hu => False.elim ((not_lt_of_ge hu) hz), fun _ => rfl⟩
  | succ r ih =>
    simp only [scan, ← credit_next c y t, Bool.and_eq_true, decide_eq_true_eq, ih (y+1)]
    exact next_prefix (fun z => z < c * (witnessed z t).card) y r

theorem empty_witnesses (T : ℕ) : witnessed 0 T = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro n hn
  obtain ⟨hp, hu⟩ := Finset.mem_Icc.mp ((mem_witnessed 0 T n).mp hn).1
  exact Nat.not_succ_le_zero 0 (hp.trans hu)

theorem check_iff (c X T : ℕ) :
    check c X T = true ↔ ∀ Y : ℕ, 0 < Y → Y ≤ X →
      Y < c * (witnessed Y T).card := by
  have hs : scan c T X 0 0 = true ↔ ∀ Y : ℕ, 0 < Y → Y ≤ X →
      Y < c * (witnessed Y T).card := by
    simpa only [empty_witnesses, Finset.card_empty, Nat.mul_zero, Nat.zero_add] using scan_iff c T X 0
  rw [check, Bool.or_eq_true, decide_eq_true_eq, hs]
  refine ⟨?_, Or.inr⟩
  rintro (h | h)
  · intro Y hy hyx
    have hw : 1 ∈ witnessed Y T := (mem_witnessed Y T 1).mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl, hy⟩, 0, Finset.mem_range.mpr (Nat.succ_pos T), rfl⟩
    have hp : 1 ≤ (witnessed Y T).card := Finset.card_pos.mpr ⟨1, hw⟩
    exact (hyx.trans_lt h).trans_le
      (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left c hp)
  · exact h

theorem time_mono {c X S T : ℕ} (hst : S ≤ T) (h : check c X S = true) :
    check c X T = true := by
  apply (check_iff c X T).mpr
  intro Y hy hyx
  have sub : witnessed Y S ⊆ witnessed Y T := by
    intro n hn
    obtain ⟨hi, k, hk, he⟩ := (mem_witnessed Y S n).mp hn
    exact (mem_witnessed Y T n).mpr ⟨hi, k, Finset.mem_range.mpr
      ((Finset.mem_range.mp hk).trans_le (Nat.succ_le_succ hst)), he⟩
  exact ((check_iff c X S).mp h Y hy hyx).trans_le
    (Nat.mul_le_mul_left c (Finset.card_le_card sub))

theorem restrict_check {c X Y T : ℕ} (hyx : Y ≤ X) (h : check c X T = true) :
    check c Y T = true :=
  (check_iff c Y T).mpr fun z hz hzy =>
    (check_iff c X T).mp h z hz (hzy.trans hyx)

private theorem within_bound {t n : ℕ} (h : within t n = true) : n ≤ 2^t := by
  induction t generalizing n with
  | zero =>
    simp only [within, decide_eq_true_eq] at h
    rw [h, pow_zero] <;> exact le_rfl
  | succ t ih =>
    simp only [within, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with hn | hs
    · rw [hn]
      exact Nat.pow_pos (by decide : 0 < (2 : ℕ))
    · have hstep : n ≤ 2 * CollatzDensity.C n := by
        unfold CollatzDensity.C
        split
        · rename_i he
          exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero he)).symm.le
        · have hl (a b : ℕ) (hb : 1 ≤ b) : a ≤ b * a := by
            simpa only [Nat.one_mul] using Nat.mul_le_mul_right a hb
          exact ((hl n 3 (by decide)).trans (Nat.le_succ _)).trans (hl _ 2 (by decide))
      rw [pow_succ' (2 : ℕ) t]
      exact hstep.trans (Nat.mul_le_mul_left 2 (ih hs))

theorem time_bound {c X T : ℕ} (hx : 0 < X) (h : check c X T = true) :
    X < c * 2^T := by
  have sub : witnessed X T ⊆ Finset.Icc 1 (2^T) := by
    intro n hn
    rw [as_filter] at hn
    obtain ⟨hi, hh⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, within_bound hh⟩
  have hb : (witnessed X T).card ≤ 2^T := by
    refine (Finset.card_le_card sub).trans ?_
    simp [Nat.card_Icc]
  exact ((check_iff c X T).mp h X hx le_rfl).trans_le (Nat.mul_le_mul_left c hb)

/-- Any successful choice of times tends to infinity for a fixed denominator. -/
theorem times_grow {c : ℕ} {τ : ℕ → ℕ} (h : ∀ X, check c X (τ X) = true) :
    Tendsto τ atTop atTop := by
  refine tendsto_atTop.2 fun N => ?_
  filter_upwards [eventually_gt_atTop (c * 2^N)] with X hx
  have hh := time_bound ((Nat.zero_le _).trans_lt hx) (h X)
  by_contra hn
  have he : τ X ≤ N := (lt_of_not_ge hn).le
  exact (not_lt_of_ge (Nat.mul_le_mul_left c
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) he))) (hx.trans hh)

/-- If this denominator works at all sizes, the first accepting time is
nondecreasing in X and describes exactly the successful time bounds. -/
theorem first_times {c : ℕ} (h : ∀ X : ℕ, ∃ T : ℕ, check c X T = true) :
    ∃ τ : ℕ → ℕ, Monotone τ ∧
      ∀ X T : ℕ, check c X T = true ↔ τ X ≤ T := by
  refine ⟨fun X => Nat.find (h X), ?_, ?_⟩
  · intro X Y hxy
    exact Nat.find_min' (h X) (restrict_check hxy (Nat.find_spec (h Y)))
  · intro X T
    exact ⟨fun ht => Nat.find_min' (h X) ht,
      fun ht => time_mono ht (Nat.find_spec (h X))⟩

end CollatzDeltaOne.Positive.Trimmed.Prefix
