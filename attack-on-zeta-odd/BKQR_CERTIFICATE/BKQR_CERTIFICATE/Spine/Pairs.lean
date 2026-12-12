import BKQR_CERTIFICATE.Spine.Saturation

/-! A small dyadic seed. The two columns below use the same ten primes
at orders five and seven. No other prime in the window needs a witness. -/

namespace BKQ.Certificate
noncomputable section

def multA : Fin 5 → ℕ := ![4, 22, 24, 25, 31]
def multB : Fin 5 → ℕ := ![204, 65, 195, 311, 429]
def leftP (i : Fin 5) : ℕ := 1 + multA i * Nat.factorial 16
def rightP (i : Fin 5) : ℕ := 1 + multB i * Nat.factorial 16

/-- Only primality of ten integers and separation of five pairs of ticks.
There are no quantifiers over the other primes. -/
def TenCheck (s : Order) : Prop :=
  ∀ i : Fin 5, (leftP i).Prime ∧ (rightP i).Prime ∧
    7 * grid 16 ≤ 16 * gap s 16 (leftP i) (rightP i)

theorem left_inj : Function.Injective leftP := by
  intro i k
  fin_cases i <;> fin_cases k <;> decide

theorem right_inj : Function.Injective rightP := by
  intro i k
  fin_cases i <;> fin_cases k <;> decide

theorem separated_columns (i k : Fin 5) : leftP i ≠ rightP k := by
  fin_cases i <;> fin_cases k <;> decide

theorem members {s : Order} (hc : TenCheck s) (i : Fin 5) :
    leftP i ∈ window 16 ∧ rightP i ∈ window 16 := by
  have ha : multA i ∈ Finset.Icc 1 (2 ^ (16 + 2)) := by
    rw [Finset.mem_Icc]
    fin_cases i <;> decide
  have hb : multB i ∈ Finset.Icc 1 (2 ^ (16 + 2)) := by
    rw [Finset.mem_Icc]
    fin_cases i <;> decide
  unfold window
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨multA i, ha, rfl⟩, (hc i).1⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨multB i, hb, rfl⟩, (hc i).2.1⟩⟩

theorem five_pair_sum {s : Order} (hc : TenCheck s) (f : ℕ → ℕ) :
    (∑ i : Fin 5, (f (leftP i) + f (rightP i))) ≤ ∑ p ∈ window 16, f p := by
  have dis : Disjoint (Finset.univ.image leftP) (Finset.univ.image rightP) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hp
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hq
    exact separated_columns i k (hi.trans hk.symm)
  have incl : Finset.univ.image leftP ∪ Finset.univ.image rightP ⊆ window 16 := by
    intro p hp
    rcases Finset.mem_union.mp hp with ha | hb
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact (members hc i).1
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
      exact (members hc i).2
  have bound : (∑ p ∈ Finset.univ.image leftP ∪ Finset.univ.image rightP, f p) ≤
      ∑ p ∈ window 16, f p :=
    Finset.sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_union dis, Finset.sum_image left_inj.injOn,
    Finset.sum_image right_inj.injOn] at bound
  rw [Finset.sum_add_distrib]
  exact bound

theorem tick_bounds (s : Order) (j p : ℕ) :
    0 ≤ tick s j p ∧ tick s j p < (grid j : ℤ) := by
  have hg : (0 : ℤ) < (grid j : ℤ) := by unfold grid; positivity
  exact ⟨Int.emod_nonneg _ hg.ne', Int.emod_lt_of_pos _ hg⟩

private theorem circle_triangle (G : ℕ) (a b q : ℤ)
    (ha : 0 ≤ a ∧ a < (G : ℤ)) (hb : 0 ≤ b ∧ b < (G : ℤ))
    (hq : 0 ≤ q ∧ q < (G : ℤ)) :
    min (a-b).natAbs (G - (a-b).natAbs) ≤
      min (a-q).natAbs (G - (a-q).natAbs) +
      min (b-q).natAbs (G - (b-q).natAbs) := by
  omega

theorem gap_triangle (s : Order) (j a b q : ℕ) :
    gap s j a b ≤ gap s j a q + gap s j b q :=
  circle_triangle (grid j) (tick s j a) (tick s j b) (tick s j q)
    (tick_bounds s j a) (tick_bounds s j b) (tick_bounds s j q)

theorem weight_lower (s : Order) {p : ℕ} (hm : p ∈ window 16) :
    15 * scale s 16 ≤ 16 * intWeight s 16 p := by
  obtain ⟨hp, _, hd, _⟩ := selected hm
  have he : exponent s ≠ 1 := by cases s <;> decide
  have hv : 1 ≤ valuation s p := by
    unfold valuation
    apply (padicValNat_dvd_iff_le_of_ne_one he (show p - 1 ≠ 0 by omega)).mp
    rw [pow_one]
    exact dvd_trans (show exponent s ∣ Nat.factorial 16 by cases s <;> decide) hd
  let v := (window 16).sup (valuation s)
  have hvp : valuation s p ≤ v := Finset.le_sup hm
  have hb : 16 * exponent s ^ (5 * (v - valuation s p)) ≤ scale s 16 := by
    calc
      _ ≤ exponent s ^ 5 * exponent s ^ (5 * (v - valuation s p)) :=
        Nat.mul_le_mul_right _ (by cases s <;> decide)
      _ = exponent s ^ (5 + 5 * (v - valuation s p)) := (pow_add _ _ _).symm
      _ ≤ exponent s ^ (5 * v) :=
        Nat.pow_le_pow_right (by cases s <;> decide) (by omega)
  change 15 * scale s 16 ≤ 16 * (scale s 16 - exponent s ^ (5 * (v - valuation s p)))
  omega

def mass16 (s : Order) : ℕ := ∑ p ∈ window 16, intWeight s 16 p

theorem mass_bounds (s : Order) (hc : TenCheck s) :
    0 < mass16 s ∧ mass16 s ≤ 262144 * scale s 16 := by
  constructor
  · have ha := (members hc 0).1
    have hl := weight_lower s ha
    have hs : 0 < scale s 16 :=
      pow_pos (show 0 < exponent s by cases s <;> decide) _
    unfold mass16
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨leftP 0, ha, by omega⟩
  · have hw : (window 16).card ≤ 262144 := by
      unfold window
      refine le_trans (Finset.card_filter_le _ _) (le_trans Finset.card_image_le ?_)
      rw [Nat.card_Icc]
      decide
    calc
      mass16 s ≤ ∑ _p ∈ window 16, scale s 16 := by
        exact Finset.sum_le_sum (fun _ _ => Nat.sub_le _ _)
      _ = (window 16).card * scale s 16 := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hw

end
end BKQ.Certificate
