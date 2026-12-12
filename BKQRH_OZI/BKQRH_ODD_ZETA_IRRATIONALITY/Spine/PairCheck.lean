import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.PairSeparation

/-!
A finite test using only natural and rational arithmetic. The logical
criterion quantifies over all levels. A successful test at one level
also applies at any earlier level, since the moduli are factorials.
-/

namespace BKQ

def rationalPhase (k p : ℕ) : ℚ :=
  (p : ℚ) ^ (3 * (k + 1) - 1) * ((p : ℚ) - 1) *
    ∑ m ∈ Finset.Ico 1 p, 1 / (m : ℚ) ^ oddOrder k

def rationalGap (k p q : ℕ) : ℚ :=
  let x := rationalPhase k p - rationalPhase k q
  |x - (round x : ℚ)|

/-- All indices of this internal test are zero based. -/
def checkPair (k j p q : ℕ) : Bool :=
  decide (p.Prime ∧ q.Prime ∧ (j+1).factorial ∣ p-1 ∧
    (j+1).factorial ∣ q-1 ∧ (1/5 : ℚ) < rationalGap k p q)

theorem rationalPhase_cast (k p : ℕ) :
    (rationalPhase k p : ℝ) = primePhase k p := by
  change (Rat.castHom ℝ) (rationalPhase k p) = _
  unfold rationalPhase primePhase
  simp only [map_mul, map_sum, map_div₀, map_pow, map_sub, map_one, map_natCast]

theorem rationalGap_cast (k p q : ℕ) :
    (rationalGap k p q : ℝ) = phaseGap k p q := by
  let x := rationalPhase k p - rationalPhase k q
  have hr : round (x : ℝ) = round x :=
    Int.map_round (Rat.castHom ℝ) Rat.cast_strictMono x
  have hx : (x : ℝ) = primePhase k p - primePhase k q := by
    unfold x
    rw [Rat.cast_sub, rationalPhase_cast, rationalPhase_cast]
  change ((|x - (round x : ℚ)| : ℚ) : ℝ) = _
  rw [Rat.cast_abs, Rat.cast_sub, Rat.cast_intCast, ← hr, hx] <;> rfl

theorem checkPair_iff (k j p q : ℕ) :
    checkPair k j p q = true ↔ p.Prime ∧ q.Prime ∧ (j+1).factorial ∣ p-1 ∧
      (j+1).factorial ∣ q-1 ∧ (1/5 : ℝ) < phaseGap k p q := by
  have he : ((1/5 : ℚ) < rationalGap k p q) ↔ (1/5 : ℝ) < phaseGap k p q := by
    rw [← rationalGap_cast, show (1/5 : ℝ) = ((1/5 : ℚ) : ℝ) by norm_num, Rat.cast_lt]
  simp only [checkPair, decide_eq_true_eq, he]

theorem checkPair_downward {k i j p q : ℕ} (hij : i ≤ j) (h : checkPair k j p q = true) :
    checkPair k i p q = true := by
  obtain ⟨hp, hq, dp, dq, hg⟩ := (checkPair_iff k j p q).mp h
  have hd : (i+1).factorial ∣ (j+1).factorial := Nat.factorial_dvd_factorial (by omega)
  exact (checkPair_iff k i p q).mpr ⟨hp, hq, hd.trans dp, hd.trans dq, hg⟩

/-- The levels may be sparse. They must be unbounded. -/
def CofinalPairs (k : ℕ) : Prop :=
  ∀ J : ℕ, ∃ j ≥ J, ∃ p q : ℕ, checkPair k j p q = true

theorem cofinal_iff_separated (k : ℕ) :
    CofinalPairs k ↔ SeparatedPairs k (1/5) := by
  constructor
  · intro h J
    obtain ⟨j, hj, p, q, ht⟩ := h J
    exact ⟨p, q, (checkPair_iff k J p q).mp (checkPair_downward hj ht)⟩
  · intro h J
    obtain ⟨p, q, ht⟩ := h J
    exact ⟨J, le_rfl, p, q, (checkPair_iff k J p q).mpr ht⟩

theorem irrational_of_cofinal_pairs (k : ℕ) (h : CofinalPairs k) :
    Irrational (riemannZeta (oddOrder k : ℂ)).re :=
  irrational_of_separated_pairs (by norm_num : (0 : ℝ) < 1 / 5)
    ((cofinal_iff_separated k).mp h)

theorem cofinal_pairs_iff (hw : ProgressionWeyl) (k : ℕ) :
    CofinalPairs k ↔ Irrational (riemannZeta (oddOrder k : ℂ)).re :=
  (cofinal_iff_separated k).trans (separated_pairs_iff hw k (by norm_num) (by norm_num))

end BKQ
