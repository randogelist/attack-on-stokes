import BKQR_CERTIFICATE.BKQRH

/-! Common finite witnesses from the iterated limits. Both orders share
the same level and cutoff. No bound on the growth of the cutoff is used. -/

namespace BKQ.Certificate.Strip
open Filter
open scoped Topology

/-- The two inequalities involve the first power of the pair kernel. -/
def Hit (k j X : ℕ) : Prop :=
  0 < pairMass k j X ∧ pairAverage k 1 j X ∈ Set.Ioo (7 / 16 : ℝ) (9 / 16)

theorem eventually_hit (hc : PairLaw evaluatedRows) (k : ℕ) (hk : Irrational (oddValue k)) :
    ∀ᶠ j in atTop, ∀ᶠ X in atTop, Hit k j X := by
  obtain ⟨row, hx, hj⟩ := hc.2 k 1
  have hm : evaluatedRows k 1 ∈ Set.Ioo (7 / 16 : ℝ) (9 / 16) := by
    norm_num [evaluatedRows, hk, Set.mem_Ioo]
  filter_upwards [hj.eventually (isOpen_Ioo.mem_nhds hm)] with j h
  exact (hc.1 k j).and ((hx j).eventually (isOpen_Ioo.mem_nhds h))

/-- The outer index j means factorial modulus (j+1)!. -/
theorem simultaneous_hits (hp : PrimeLimitEvaluation) (ha : AperyAtThree)
    (hd : DiskBounds) (cx : CX_BKQRH) :
    ∀ᶠ j in atTop, ∀ᶠ X in atTop, Hit 1 j X ∧ Hit 2 j X := by
  obtain ⟨h5, h7⟩ := rows_of_bkqrh hp ha hd cx
  obtain ⟨_, ⟨c, hc, _, _⟩, _⟩ := cx
  have he := hp c hc
  rw [he] at hc
  filter_upwards [eventually_hit hc 1 h5, eventually_hit hc 2 h7] with j hj5 hj7
  exact hj5.and hj7

theorem finite_witnesses (hp : PrimeLimitEvaluation) (ha : AperyAtThree)
    (hd : DiskBounds) (cx : CX_BKQRH) (J N : ℕ) :
    ∃ j ≥ J, ∃ X ≥ N, Hit 1 j X ∧ Hit 2 j X := by
  obtain ⟨j, hj, hjoint⟩ :=
    ((eventually_ge_atTop J).and (simultaneous_hits hp ha hd cx)).exists
  obtain ⟨X, hX, hhit⟩ := ((eventually_ge_atTop N).and hjoint).exists
  exact ⟨j, hj, X, hX, hhit⟩


/-- Computable versions of the prime weights and harmonic phases. -/
def qWeight (k p : ℕ) : ℚ :=
  1 - 1 / (oddOrder k : ℚ) ^ (5 * padicValNat (oddOrder k) (p - 1))

def qPhase (k p : ℕ) : ℚ :=
  (p : ℚ) ^ (3 * (k + 1) - 1) * ((p : ℚ) - 1) *
    ∑ m ∈ Finset.Ico 1 p, 1 / (m : ℚ) ^ oddOrder k

def qKernel (x : ℚ) : ℚ := 1 - 2 * |x - (round x : ℚ)|

def qMass (k j X : ℕ) : ℚ := ∑ p ∈ primeWindow j X, qWeight k p

def qAverage (k j X : ℕ) : ℚ :=
  (∑ p ∈ primeWindow j X, ∑ q ∈ primeWindow j X,
    qWeight k p * qWeight k q * qKernel (qPhase k p - qPhase k q)) / qMass k j X ^ 2

def checkRow (k j X : ℕ) : Bool :=
  decide (0 < qMass k j X ∧ 7 / 16 < qAverage k j X ∧ qAverage k j X < 9 / 16)

def checkBoth (j X : ℕ) : Bool := checkRow 1 j X && checkRow 2 j X

theorem castWeight (k p : ℕ) : (qWeight k p : ℝ) = primeWeight k p := by
  simp [qWeight, primeWeight]

theorem castPhase (k p : ℕ) : (qPhase k p : ℝ) = primePhase k p := by
  change (Rat.castHom ℝ) (qPhase k p) = _
  unfold qPhase primePhase
  simp only [map_mul, map_sum, map_div₀, map_pow, map_sub, map_one, map_natCast]

theorem castKernel (x : ℚ) : (qKernel x : ℝ) = pairKernel 1 (x : ℝ) := by
  have hr : round (x : ℝ) = round x :=
    Int.map_round (Rat.castHom ℝ) Rat.cast_strictMono x
  simp [qKernel, pairKernel, hr]

theorem castMass (k j X : ℕ) : (qMass k j X : ℝ) = pairMass k j X := by
  simp only [qMass, Rat.cast_sum, castWeight, pairMass]

theorem castAverage (k j X : ℕ) : (qAverage k j X : ℝ) = pairAverage k 1 j X := by
  simp only [qAverage, Rat.cast_div, Rat.cast_pow, Rat.cast_sum, Rat.cast_mul, castWeight,
    castKernel, Rat.cast_sub, castPhase, castMass, pairAverage]

theorem checkRow_iff (k j X : ℕ) : checkRow k j X = true ↔ Hit k j X := by
  rw [checkRow, decide_eq_true_eq, Hit, ← castMass, ← castAverage, Set.mem_Ioo]
  rw [show (7 / 16 : ℝ) = ((7 / 16 : ℚ) : ℝ) by norm_num,
      show (9 / 16 : ℝ) = ((9 / 16 : ℚ) : ℝ) by norm_num]
  simp only [Rat.cast_lt, Rat.cast_pos]

theorem checkBoth_iff (j X : ℕ) :
    checkBoth j X = true ↔ Hit 1 j X ∧ Hit 2 j X := by
  simp only [checkBoth, Bool.and_eq_true, checkRow_iff]

theorem checkBoth_success (hp : PrimeLimitEvaluation) (ha : AperyAtThree)
    (hd : DiskBounds) (cx : CX_BKQRH) (J N : ℕ) :
    ∃ j ≥ J, ∃ X ≥ N, checkBoth j X = true := by
  obtain ⟨j, hj, X, hX, h⟩ := finite_witnesses hp ha hd cx J N
  exact ⟨j, hj, X, hX, (checkBoth_iff j X).mpr h⟩

end BKQ.Certificate.Strip
