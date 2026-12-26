import MasterPackage.HardyLittlewood.RoughFourth.Spine.Sample

/-!
# Factor counts and necessary support conditions in §39

For the fixed roughness parameter 1/j the bound 3^j < X suffices
to exclude j + 1 distinct prime divisors at either entry.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace MasterPackage.HardyLittlewood.RoughFourth

theorem product_of_powers (s : Finset ℕ) (j : ℕ) :
    (∏ p ∈ s, p ^ j) = (∏ p ∈ s, p) ^ j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih => rw [Finset.prod_insert hp, Finset.prod_insert hp, ih, mul_pow]

theorem Rough.card_le {j X m : ℕ} (hr : Rough j X m) (hm0 : 0 < m)
    (hm : m ≤ 3 * X) (hlarge : 3 ^ j < X) : m.primeFactors.card ≤ j := by
  have hx : 0 < X := by omega
  have hprod : (∏ p ∈ m.primeFactors, p) ≤ m := by
    apply Nat.le_of_dvd hm0
    exact Nat.prod_primeFactors_dvd m
  have hlo : X ^ m.primeFactors.card ≤ m ^ j := by
    calc
      X ^ m.primeFactors.card = ∏ _p ∈ m.primeFactors, X := by
        rw [Finset.prod_const]
      _ ≤ ∏ p ∈ m.primeFactors, p ^ j :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (hr p hp).le)
      _ = (∏ p ∈ m.primeFactors, p) ^ j := product_of_powers _ _
      _ ≤ m ^ j := Nat.pow_le_pow_left hprod j
  have hhi : m ^ j < X ^ (j + 1) := by
    calc
      m ^ j ≤ (3 * X) ^ j := Nat.pow_le_pow_left hm j
      _ = 3 ^ j * X ^ j := mul_pow _ _ _
      _ < X * X ^ j := Nat.mul_lt_mul_of_pos_right hlarge (pow_pos hx j)
      _ = X ^ (j + 1) := by rw [pow_succ, Nat.mul_comm]
  by_contra hc
  have hge : j + 1 ≤ m.primeFactors.card := by omega
  exact (not_le_of_gt (lt_of_le_of_lt hlo hhi)) (Nat.pow_le_pow_right hx hge)

theorem Keep.card_le {j X m : ℕ} (hk : Keep j X m) (hm : m ≤ 3 * X)
    (hX : 3 ^ j < X) : m.primeFactors.card ≤ j :=
  hk.rough.card_le (lt_trans Nat.zero_lt_one hk.gt_one) hm hX

theorem sample_card_le {h j X n : ℕ} (hX : 3 ^ j < X) (hh : h ≤ X)
    (hn : n ∈ Finset.Ioc X (2 * X)) (hab : A0 h j X n ≠ 0 ∨ B0 h j X n ≠ 0) :
    n.primeFactors.card ≤ j ∧ (n + h).primeFactors.card ≤ j := by
  have hu := (Finset.mem_Ioc.mp hn).2
  have hkeep : Keep j X n ∧ Keep j X (n + h) := hab.elim A0_support B0_support
  obtain ⟨hk, hk'⟩ := hkeep
  exact ⟨hk.card_le (by omega) hX, hk'.card_le (by omega) hX⟩

/-- The upper weight excludes exactly one or two quarter-power marks. -/
theorem Keep.W_marks {j X m : ℕ} (hk : Keep j X m) (hw : W j X m ≠ 0) :
    belowQuarter X m.primeFactors = ∅ ∨
      3 ≤ (belowQuarter X m.primeFactors).card := by
  by_cases hs : (belowQuarter X m.primeFactors).Nonempty
  · right
    by_contra hc
    have hu : U j X m.primeFactors = 0 := by
      unfold U
      apply upperOn_eq_zero_of_card_le_two hs (by omega)
      intro q _ hq p _ _
      exact twoMarks_first hq j X p
    exact hw (by simp [W, RU, primeInd, hk.rough, hk.not_prime, hu])
  · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hs)

theorem A0_marks {h j X n : ℕ} (ha : A0 h j X n ≠ 0) :
    (belowQuarter X n.primeFactors = ∅ ∨ 3 ≤ (belowQuarter X n.primeFactors).card) ∧
    (belowQuarter X (n + h).primeFactors = ∅ ∨
      3 ≤ (belowQuarter X (n + h).primeFactors).card) := by
  obtain ⟨⟨hk, hk'⟩, hw⟩ := A0_ne_zero.mp ha
  unfold Araw at hw
  exact ⟨hk.W_marks (fun hz => hw (by rw [hz, zero_mul])),
    hk'.W_marks (fun hz => hw (by rw [hz, mul_zero]))⟩

/-- The strict arithmetic implications of the one-mark plateau in (125). -/
theorem plateau_125 {t u : ℝ} (hu : 0 ≤ u)
    (ht : plateauRatio * (sigmaLevel - u) / 2 < t) :
    1 / 2 < 2 * t + u ∧ 1 / 4 < t + u := by
  unfold plateauRatio sigmaLevel rho at ht
  constructor <;> linarith

theorem triple_plateau_125 {t u : ℝ} (hu : 0 ≤ u) (htu : t < u)
    (ht : plateauRatio * (sigmaLevel - u) / 2 < t) : 1 / 3 < t + u := by
  have h := (plateau_125 hu ht).1
  linarith

/-- In the residual sum for E a nonzero mark has a smaller prime. -/
theorem Keep.E_mark {j X m : ℕ} (hk : Keep j X m) (hm : m ≤ 3 * X)
    (he : E j X m ≠ 0) :
    ∃ p ∈ belowRoot X m.primeFactors,
      ((belowRoot X m.primeFactors).filter (· < p)).Nonempty ∧
      oneMark X (belowRoot X m.primeFactors) p ≠ 0 := by
  let s := belowRoot X m.primeFactors
  have hs : s.Nonempty := composite_root_mark hk.gt_one hm hk.not_prime
  have hq := s.min'_mem hs
  have hmin : ∀ l ∈ s, s.min' hs ≤ l := fun l hl => s.min'_le l hl
  have hone : oneMark X s (s.min' hs) = 1 := by
    unfold oneMark
    exact orderedSquare_first hmin _ _ _
  have hv : lowerOn s (oneMark X s) ≠ 0 := by
    intro hz
    have hz' : V X m.primeFactors = 0 := hz
    exact he (by simp [E, RV, primeInd, hk.rough, hk.not_prime, hz'])
  rw [lowerOn_eq_erase hq hone] at hv
  by_contra hn
  apply hv
  rw [neg_eq_zero]
  refine Finset.sum_eq_zero ?_
  intro p hp
  obtain ⟨hne, hps⟩ := Finset.mem_erase.mp hp
  have hqp : s.min' hs < p := lt_of_le_of_ne (hmin p hps) (Ne.symm hne)
  by_contra hmark
  exact hn ⟨p, hps, ⟨s.min' hs, Finset.mem_filter.mpr ⟨hq, hqp⟩⟩, hmark⟩

/-- Two distinct root marks cannot exhaust the prime factors of a kept entry. -/
theorem Keep.E_card {j X m : ℕ} (hk : Keep j X m) (hm : m ≤ 3 * X)
    (he : E j X m ≠ 0) : 3 ≤ m.primeFactors.card := by
  obtain ⟨p, hp, ⟨q, hq⟩, _⟩ := hk.E_mark hm he
  obtain ⟨hqr, hqp⟩ := Finset.mem_filter.mp hq
  have hpm : p ∈ m.primeFactors := (Finset.mem_filter.mp hp).1
  have hqm : q ∈ m.primeFactors := (Finset.mem_filter.mp hqr).1
  have hp2 : p ^ 2 ≤ 3 * X := (Finset.mem_filter.mp hp).2
  have hsub : ({q, p} : Finset ℕ) ⊆ m.primeFactors := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact hqm
    · exact hpm
  have htwo : ({q, p} : Finset ℕ).card = 2 := by simp [ne_of_lt hqp]
  by_contra hc
  have heq : ({q, p} : Finset ℕ) = m.primeFactors :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hmax : largest m = p := by
    unfold largest
    rw [← heq, Finset.sup_insert, Finset.sup_singleton]
    exact sup_eq_right.mpr hqp.le
  have hbad := hk.two (by rw [← heq, htwo])
  rw [hmax] at hbad
  exact (not_le_of_gt hbad) hp2

theorem B0_card {h j X n : ℕ} (hh : h ≤ X) (hn : n ∈ Finset.Ioc X (2 * X))
    (hb : B0 h j X n ≠ 0) :
    3 ≤ n.primeFactors.card ∨ 3 ≤ (n + h).primeFactors.card := by
  obtain ⟨⟨hk, hk'⟩, hbraw⟩ := B0_ne_zero.mp hb
  have hu := (Finset.mem_Ioc.mp hn).2
  by_cases he : E j X n = 0
  · right
    apply hk'.E_card (by omega)
    intro he'
    exact hbraw (by simp [Braw_eq, he, he'])
  · exact Or.inl (hk.E_card (by omega) he)

/-- A nonzero square supplies a definite subset product beyond its plateau.
The witness uses only primes strictly below the selected mark. -/
theorem oneMark_witness {X p : ℕ} {s : Finset ℕ}
    (hs : (s.filter (· < p)).Nonempty) (hp : oneMark X s p ≠ 0) :
    ∃ t ∈ (s.filter (· < p)).powerset,
      plateauRatio * (sigmaLevel - logScale X p) / 2 <
        logScale X (∏ q ∈ t, q) := by
  by_contra h
  apply hp
  unfold oneMark
  apply orderedSquare_zero hs
  intro t ht
  have hle : logScale X (∏ q ∈ t, q) ≤
      plateauRatio * (sigmaLevel - logScale X p) / 2 :=
    le_of_not_gt (fun hgt => h ⟨t, ht, hgt⟩)
  simpa only [mul_div_assoc] using hle

theorem Keep.E_witness {j X m : ℕ} (hk : Keep j X m) (hm : m ≤ 3 * X)
    (hX : 1 ≤ X) (he : E j X m ≠ 0) :
    ∃ p ∈ belowRoot X m.primeFactors,
      ∃ t ∈ ((belowRoot X m.primeFactors).filter (· < p)).powerset,
        1 / 2 < 2 * logScale X (∏ q ∈ t, q) + logScale X p ∧
        1 / 4 < logScale X (∏ q ∈ t, q) + logScale X p := by
  obtain ⟨p, hp, hs, hmark⟩ := hk.E_mark hm he
  obtain ⟨t, ht, hgt⟩ := oneMark_witness hs hmark
  have hpm : p ∈ m.primeFactors := (Finset.mem_filter.mp hp).1
  have hpos : 1 ≤ p := (Nat.mem_primeFactors.mp hpm).1.pos
  have hu : 0 ≤ logScale X p := by
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpos))
      (Real.log_nonneg (by exact_mod_cast hX))
  exact ⟨p, hp, t, ht, plateau_125 hu hgt⟩

/-- The two starts may be equal. A nonzero summand forces all four
entries through the same filter and the same finite factor bound. -/
theorem four_entry_support {h j X n m : ℕ} {a b : ℝ} (hX : 3 ^ j < X) (hh : h ≤ X)
    (hn : n ∈ Finset.Ioc X (2 * X)) (hm : m ∈ Finset.Ioc X (2 * X))
    (hz : (b * A0 h j X n * A0 h j X m + a * B0 h j X n * B0 h j X m) / (a + b) ≠ 0) :
    ∀ r ∈ ({n, n+h, m, m+h} : Finset ℕ), Keep j X r ∧ r.primeFactors.card ≤ j := by
  have left : A0 h j X n ≠ 0 ∨ B0 h j X n ≠ 0 := by
    by_contra! hzero
    exact hz (by simp [hzero.1, hzero.2])
  have right : A0 h j X m ≠ 0 ∨ B0 h j X m ≠ 0 := by
    by_contra! hzero
    exact hz (by simp [hzero.1, hzero.2])
  have kn : Keep j X n ∧ Keep j X (n+h) := left.elim A0_support B0_support
  have km : Keep j X m ∧ Keep j X (m+h) := right.elim A0_support B0_support
  have cn := sample_card_le hX hh hn left
  have cm := sample_card_le hX hh hm right
  intro r hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨kn.1, cn.1⟩
  · exact ⟨kn.2, cn.2⟩
  · exact ⟨km.1, cm.1⟩
  · exact ⟨km.2, cm.2⟩

end MasterPackage.HardyLittlewood.RoughFourth
