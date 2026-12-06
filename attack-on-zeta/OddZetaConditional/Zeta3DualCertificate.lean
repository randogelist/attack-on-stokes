import OddZetaConditional
import OddZetaConditional.FactorialSeparation
import OddZetaConditional.Zeta3RationalInterval
import Mathlib.Tactic

/-!
# Sharp two-sided integer admission for the existing zeta-three roots

For r = U/V and a strict enclosure r + 1/S < x < r + 1/T, this
integer checker admits either adjacent cell allowed by F <= T. Both
arithmetic endpoints are inclusive: strictness is supplied by the
analytic enclosure. The second branch detects a carry past the integer
immediately above F*r.

The checker rejects nonpositive parameters, an empty enclosure (T >= S),
and a failed budget. Under valid parameters its failure set is exactly
the OPEN residue band 1-F/T < R/V < 1-F/S.

The actual-root specialization retains determinantRoot 3 n. The strict
two-sided enclosure and arithmetic cofinality are explicit inputs to the
receivers below. No proof of either input or of unconditional zeta-three
irrationality is asserted. The general shifted rational-interval checker
is also specialized below; it removes the budget while retaining these
same roots and the same explicit strict enclosure.

PREPARED_SOURCE: static review only; no local Lean/Lake execution,
native elaboration, kernel audit, or certification is claimed.
-/

set_option autoImplicit false

namespace AttackOnZeta.Zeta3DualCertificate

def quotient (F : ℕ) (U : ℤ) (V : ℕ) : ℤ :=
  ((F : ℤ) * U) / (V : ℤ)

def remainder (F : ℕ) (U : ℤ) (V : ℕ) : ℤ :=
  ((F : ℤ) * U) % (V : ℤ)

/-- Positivity, nonempty strict enclosure, and the two-cell budget. -/
def ValidParameters (F S T V : ℕ) : Prop :=
  0 < F ∧ 0 < S ∧ 0 < T ∧ 0 < V ∧ T < S ∧ F ≤ T

/-- The strict upper error permits equality in this integer test. -/
def NoCarry (F T : ℕ) (U : ℤ) (V : ℕ) : Prop :=
  (T : ℤ) * remainder F U V + (F : ℤ) * (V : ℤ) ≤
    (T : ℤ) * (V : ℤ)

/-- The strict lower error permits equality at the carry boundary. -/
def Carry (F S : ℕ) (U : ℤ) (V : ℕ) : Prop :=
  (S : ℤ) * (V : ℤ) ≤
    (S : ℤ) * remainder F U V + (F : ℤ) * (V : ℤ)

def DualConditions (F S T : ℕ) (U : ℤ) (V : ℕ) : Prop :=
  ValidParameters F S T V ∧ (NoCarry F T U V ∨ Carry F S U V)

instance (F S T V : ℕ) : Decidable (ValidParameters F S T V) := by
  unfold ValidParameters
  infer_instance

instance (F T : ℕ) (U : ℤ) (V : ℕ) : Decidable (NoCarry F T U V) := by
  unfold NoCarry
  infer_instance

instance (F S : ℕ) (U : ℤ) (V : ℕ) : Decidable (Carry F S U V) := by
  unfold Carry
  infer_instance

instance (F S T : ℕ) (U : ℤ) (V : ℕ) : Decidable (DualConditions F S T U V) := by
  unfold DualConditions
  infer_instance

def dualCheck (F S T : ℕ) (U : ℤ) (V : ℕ) : Bool :=
  decide (DualConditions F S T U V)

theorem dualCheck_iff (F S T : ℕ) (U : ℤ) (V : ℕ) :
    dualCheck F S T U V = true ↔ DualConditions F S T U V := by
  simp [dualCheck]

theorem dualCheck_reject_invalid (F S T : ℕ) (U : ℤ) (V : ℕ)
    (hbad : ¬ ValidParameters F S T V) : dualCheck F S T U V = false := by
  simp [dualCheck, DualConditions, hbad]

/-- Exact integer description of failure; both band boundaries are open. -/
theorem dualCheck_false_iff (F S T : ℕ) (U : ℤ) (V : ℕ)
    (hv : ValidParameters F S T V) :
    dualCheck F S T U V = false ↔
      (T : ℤ) * (V : ℤ) <
          (T : ℤ) * remainder F U V + (F : ℤ) * (V : ℤ) ∧
        (S : ℤ) * remainder F U V + (F : ℤ) * (V : ℤ) <
          (S : ℤ) * (V : ℤ) := by
  simp [dualCheck, DualConditions, hv, NoCarry, Carry, not_or, not_le]

/-- Equality in the no-carry branch is accepted under a strict upper error. -/
theorem noCarry_boundary_example :
    dualCheck 1 4 2 2 4 = true ∧ ¬ Carry 1 4 2 4 := by
  decide

/-- Equality in the new carry branch is accepted; the other branch fails. -/
theorem carry_boundary_example :
    dualCheck 1 4 2 3 4 = true ∧ ¬ NoCarry 1 2 3 4 := by
  decide

noncomputable section

private theorem fraction_sum_identity (F D : ℕ) (R : ℤ) (V : ℕ)
    (hDN : 0 < D) (hVN : 0 < V) :
    (R : ℝ) / (V : ℝ) + (F : ℝ) / (D : ℝ) =
      ((D : ℝ) * (R : ℝ) + (F : ℝ) * (V : ℝ)) /
        ((D : ℝ) * (V : ℝ)) := by
  have hD : 0 < (D : ℝ) := by exact_mod_cast hDN
  have hV : 0 < (V : ℝ) := by exact_mod_cast hVN
  field_simp [hD.ne', hV.ne'] <;> ring

private theorem fraction_sum_le_one_iff (F D : ℕ) (R : ℤ) (V : ℕ)
    (hDN : 0 < D) (hVN : 0 < V) :
    (R : ℝ) / (V : ℝ) + (F : ℝ) / (D : ℝ) ≤ 1 ↔
      (D : ℤ) * R + (F : ℤ) * (V : ℤ) ≤ (D : ℤ) * (V : ℤ) := by
  have hD : 0 < (D : ℝ) := by exact_mod_cast hDN
  have hV : 0 < (V : ℝ) := by exact_mod_cast hVN
  rw [fraction_sum_identity F D R V hDN hVN,
    div_le_iff₀ (mul_pos hD hV)]
  simp only [one_mul]
  constructor <;> intro h <;> exact_mod_cast h

private theorem one_le_fraction_sum_iff (F D : ℕ) (R : ℤ) (V : ℕ)
    (hDN : 0 < D) (hVN : 0 < V) :
    1 ≤ (R : ℝ) / (V : ℝ) + (F : ℝ) / (D : ℝ) ↔
      (D : ℤ) * (V : ℤ) ≤ (D : ℤ) * R + (F : ℤ) * (V : ℤ) := by
  have hD : 0 < (D : ℝ) := by exact_mod_cast hDN
  have hV : 0 < (V : ℝ) := by exact_mod_cast hVN
  rw [fraction_sum_identity F D R V hDN hVN,
    le_div_iff₀ (mul_pos hD hV)]
  simp only [one_mul]
  constructor <;> intro h <;> exact_mod_cast h

/-- The real-coordinate failure band is exact, not an estimate of
how often the actual deterministic residues lie in it. -/
theorem dualCheck_false_iff_band (F S T : ℕ) (U : ℤ) (V : ℕ)
    (hv : ValidParameters F S T V) :
    dualCheck F S T U V = false ↔
      1 - (F : ℝ) / (T : ℝ) < (remainder F U V : ℝ) / (V : ℝ) ∧
        (remainder F U V : ℝ) / (V : ℝ) < 1 - (F : ℝ) / (S : ℝ) := by
  obtain ⟨hFN, hSN, hTN, hVN, hTS, hFT⟩ := hv
  have hvalid : ValidParameters F S T V := ⟨hFN, hSN, hTN, hVN, hTS, hFT⟩
  have hfail : dualCheck F S T U V = false ↔
      ¬ NoCarry F T U V ∧ ¬ Carry F S U V := by
    simp [dualCheck, DualConditions, hvalid, not_or]
  have hn : NoCarry F T U V ↔
      (remainder F U V : ℝ) / (V : ℝ) + (F : ℝ) / (T : ℝ) ≤ 1 :=
    (fraction_sum_le_one_iff F T (remainder F U V) V hTN hVN).symm
  have hc : Carry F S U V ↔
      1 ≤ (remainder F U V : ℝ) / (V : ℝ) + (F : ℝ) / (S : ℝ) :=
    (one_le_fraction_sum_iff F S (remainder F U V) V hSN hVN).symm
  simp only [hfail, hn, hc, not_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Every admitted strict enclosure occupies one of two explicit open
integer cells. The budget is used only to cap the carry cell. -/
theorem dualCheck_cells (x : ℝ) (F S T : ℕ) (U : ℤ) (V : ℕ)
    (hl : (U : ℝ) / (V : ℝ) + 1 / (S : ℝ) < x)
    (hu : x < (U : ℝ) / (V : ℝ) + 1 / (T : ℝ))
    (H : dualCheck F S T U V = true) :
    ((quotient F U V : ℝ) < (F : ℝ) * x ∧
        (F : ℝ) * x < (quotient F U V : ℝ) + 1) ∨
      ((quotient F U V : ℝ) + 1 < (F : ℝ) * x ∧
        (F : ℝ) * x < (quotient F U V : ℝ) + 2) := by
  obtain ⟨hv, hbranches⟩ := (dualCheck_iff F S T U V).mp H
  obtain ⟨hFN, hSN, hTN, hVN, hTS, hFT⟩ := hv
  have hF : 0 < (F : ℝ) := by exact_mod_cast hFN
  have hS : 0 < (S : ℝ) := by exact_mod_cast hSN
  have hT : 0 < (T : ℝ) := by exact_mod_cast hTN
  have hV : 0 < (V : ℝ) := by exact_mod_cast hVN
  have hVI : 0 < (V : ℤ) := by exact_mod_cast hVN
  let b : ℤ := quotient F U V
  let R : ℤ := remainder F U V
  have hsplit : b * (V : ℤ) + R = (F : ℤ) * U :=
    Int.ediv_mul_add_emod ((F : ℤ) * U) (V : ℤ)
  have hR0I : 0 ≤ R := Int.emod_nonneg _ hVI.ne'
  have hRltI : R < (V : ℤ) := by
    dsimp only [R, remainder]
    have h := Int.emod_lt_abs ((F : ℤ) * U) hVI.ne'
    simpa only [abs_of_pos hVI] using h
  have hR0 : 0 ≤ (R : ℝ) := by exact_mod_cast hR0I
  have hRlt : (R : ℝ) < (V : ℝ) := by exact_mod_cast hRltI
  have hsplitR : (b : ℝ) * (V : ℝ) + (R : ℝ) =
      (F : ℝ) * (U : ℝ) := by exact_mod_cast hsplit
  have hread : (F : ℝ) * ((U : ℝ) / (V : ℝ)) =
      (b : ℝ) + (R : ℝ) / (V : ℝ) := by
    field_simp [hV.ne']
    nlinarith only [hsplitR]
  have hlower : (b : ℝ) + (R : ℝ) / (V : ℝ) + (F : ℝ) / (S : ℝ) <
      (F : ℝ) * x := by
    calc
      _ = (F : ℝ) * ((U : ℝ) / (V : ℝ) + 1 / (S : ℝ)) := by
        rw [mul_add, hread]
        ring
      _ < (F : ℝ) * x := mul_lt_mul_of_pos_left hl hF
  have hupper : (F : ℝ) * x <
      (b : ℝ) + (R : ℝ) / (V : ℝ) + (F : ℝ) / (T : ℝ) := by
    calc
      _ < (F : ℝ) * ((U : ℝ) / (V : ℝ) + 1 / (T : ℝ)) :=
        mul_lt_mul_of_pos_left hu hF
      _ = _ := by rw [mul_add, hread]; ring
  have hfrac0 : 0 ≤ (R : ℝ) / (V : ℝ) := div_nonneg hR0 hV.le
  have hfraclt : (R : ℝ) / (V : ℝ) < 1 :=
    (div_lt_iff₀ hV).2 (by simpa only [one_mul] using hRlt)
  have hbudget : (F : ℝ) / (T : ℝ) ≤ 1 := by
    apply (div_le_iff₀ hT).2
    simpa only [one_mul] using (show (F : ℝ) ≤ (T : ℝ) by exact_mod_cast hFT)
  have hbase : (b : ℝ) < (F : ℝ) * x := by
    have hpositive : 0 < (F : ℝ) / (S : ℝ) := div_pos hF hS
    linarith only [hlower, hfrac0, hpositive]
  change ((b : ℝ) < (F : ℝ) * x ∧ (F : ℝ) * x < (b : ℝ) + 1) ∨
    ((b : ℝ) + 1 < (F : ℝ) * x ∧ (F : ℝ) * x < (b : ℝ) + 2)
  rcases hbranches with hn | hc
  · have hgap : (R : ℝ) / (V : ℝ) + (F : ℝ) / (T : ℝ) ≤ 1 :=
      (fraction_sum_le_one_iff F T R V hTN hVN).2 hn
    exact Or.inl ⟨hbase, by linarith only [hupper, hgap]⟩
  · have hcarry : 1 ≤ (R : ℝ) / (V : ℝ) + (F : ℝ) / (S : ℝ) :=
      (one_le_fraction_sum_iff F S R V hSN hVN).2 hc
    exact Or.inr ⟨by linarith only [hlower, hcarry],
      by linarith only [hupper, hfraclt, hbudget]⟩

theorem dualCheck_sound (x : ℝ) (F S T : ℕ) (U : ℤ) (V : ℕ)
    (hl : (U : ℝ) / (V : ℝ) + 1 / (S : ℝ) < x)
    (hu : x < (U : ℝ) / (V : ℝ) + 1 / (T : ℝ))
    (H : dualCheck F S T U V = true) :
    ∀ z : ℤ, (F : ℝ) * x ≠ (z : ℝ) := by
  intro z hz
  rcases dualCheck_cells x F S T U V hl hu H with h | h
  · obtain ⟨hlo, hhi⟩ := h
    rw [hz] at hlo hhi
    have hli : quotient F U V < z := by exact_mod_cast hlo
    have hri : z < quotient F U V + 1 := by exact_mod_cast hhi
    omega
  · obtain ⟨hlo, hhi⟩ := h
    rw [hz] at hlo hhi
    have hli : quotient F U V + 1 < z := by exact_mod_cast hlo
    have hri : z < quotient F U V + 2 := by exact_mod_cast hhi
    omega

/-! ## The unchanged determinant roots and their two error denominators -/

abbrev root (n : ℕ) : ℚ := determinantRoot 3 n

def lowerDen (n : ℕ) : ℕ := (n + 1) ^ 2 * (n + 2) ^ 2

def upperDen (n : ℕ) : ℕ := n ^ 2 * (n + 1) ^ 2

theorem lowerDen_pos (n : ℕ) : 0 < lowerDen n := by
  unfold lowerDen
  positivity

theorem upperDen_pos (n : ℕ) (hn : 1 ≤ n) : 0 < upperDen n := by
  have hn0 : 0 < n := by omega
  unfold upperDen
  positivity

theorem upperDen_lt_lowerDen (n : ℕ) : upperDen n < lowerDen n := by
  have hs : n ^ 2 < (n + 2) ^ 2 := by
    have hsq : (n + 2) ^ 2 = n ^ 2 + 4 * n + 4 := by ring
    omega
  have hp : 0 < (n + 1) ^ 2 := by positivity
  have h := mul_lt_mul_of_pos_left hs hp
  simpa only [upperDen, lowerDen, Nat.mul_comm] using h

theorem self_le_upperDen (n : ℕ) (hn : 1 ≤ n) : n ≤ upperDen n := by
  have hs : n ≤ n ^ 2 := by
    simpa only [Nat.mul_one, pow_two] using Nat.mul_le_mul_left n hn
  have hp : n ^ 2 ≤ n ^ 2 * (n + 1) ^ 2 :=
    Nat.le_mul_of_pos_right _ (by positivity)
  exact hs.trans hp

/-- OPEN formal input: the actual determinant's strict two-sided error
bound. The checker and its receiver do not manufacture this input. -/
def StrictDeterminantEnclosure : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (root n : ℝ) + 1 / (lowerDen n : ℝ) < oddZeta 1 ∧
      oddZeta 1 < (root n : ℝ) + 1 / (upperDen n : ℝ)

/-- This is the old one-sided enclosure proposition, written without
importing its certificate module or the unfinished matrix chain. -/
theorem strictEnclosure_relaxes (E : StrictDeterminantEnclosure) :
    ∀ n : ℕ, 1 ≤ n →
      (root n : ℝ) < oddZeta 1 ∧
        oddZeta 1 ≤ (root n : ℝ) + 1 / (upperDen n : ℝ) := by
  intro n hn
  have h := E n hn
  have hp : 0 < 1 / (lowerDen n : ℝ) := by
    have hpos : 0 < (lowerDen n : ℝ) := by exact_mod_cast lowerDen_pos n
    exact one_div_pos.mpr hpos
  exact ⟨by linarith only [h.1, hp], h.2.le⟩

def dualDeterminantCheck (k n : ℕ) : Bool :=
  dualCheck k.factorial (lowerDen n) (upperDen n) (root n).num (root n).den

theorem dualDeterminantCheck_sound (E : StrictDeterminantEnclosure)
    (k n : ℕ) (hn : 1 ≤ n) (H : dualDeterminantCheck k n = true) :
    ∀ z : ℤ, (k.factorial : ℝ) * oddZeta 1 ≠ (z : ℝ) := by
  have h := E n hn
  apply dualCheck_sound (oddZeta 1) k.factorial (lowerDen n) (upperDen n)
    (root n).num (root n).den
  · simpa only [Rat.cast_def] using h.1
  · simpa only [Rat.cast_def] using h.2
  · exact H

theorem ne_rat_of_dualDeterminantCheck (E : StrictDeterminantEnclosure)
    (k n : ℕ) (hn : 1 ≤ n) (H : dualDeterminantCheck k n = true)
    (q : ℚ) (hq : q.den ≤ k) : oddZeta 1 ≠ (q : ℝ) := by
  obtain ⟨z, hz⟩ := FactorialSeparation.rational_factorial_integer q k hq
  intro he
  apply dualDeterminantCheck_sound E k n hn H z
  rw [he]
  exact hz

def diagonalCheck (k : ℕ) : Bool := dualDeterminantCheck k k.factorial

/-- For F = n = k!, all guards are automatic, including F <= T. -/
theorem diagonal_parameters (k : ℕ) :
    ValidParameters k.factorial (lowerDen k.factorial) (upperDen k.factorial)
      (root k.factorial).den := by
  have hn : 1 ≤ k.factorial := Nat.one_le_of_lt (Nat.factorial_pos k)
  exact ⟨Nat.factorial_pos k, lowerDen_pos _, upperDen_pos _ hn,
    (root k.factorial).den_pos, upperDen_lt_lowerDen _, self_le_upperDen _ hn⟩

theorem diagonalCheck_iff (k : ℕ) :
    diagonalCheck k = true ↔
      NoCarry k.factorial (upperDen k.factorial)
        (root k.factorial).num (root k.factorial).den ∨
      Carry k.factorial (lowerDen k.factorial)
        (root k.factorial).num (root k.factorial).den := by
  unfold diagonalCheck dualDeterminantCheck
  rw [dualCheck_iff]
  simp only [DualConditions, diagonal_parameters, true_and]

theorem diagonalCheck_sound (E : StrictDeterminantEnclosure)
    (k : ℕ) (H : diagonalCheck k = true) :
    ∀ z : ℤ, (k.factorial : ℝ) * oddZeta 1 ≠ (z : ℝ) :=
  dualDeterminantCheck_sound E k k.factorial
    (Nat.one_le_of_lt (Nat.factorial_pos k)) H

/-! ## General shifted admission for the same roots, without the budget -/

/-- The interval starts at root n + 1/lowerDen n. Its width is exactly
1/upperDen n - 1/lowerDen n. The determinant root itself is unchanged. -/
def shiftedDeterminantCheck (k n : ℕ) : Bool :=
  Zeta3RationalInterval.shiftedCheck k.factorial (lowerDen n) (upperDen n)
    (root n).num (root n).den

theorem shiftedDeterminantCheck_sound (E : StrictDeterminantEnclosure)
    (k n : ℕ) (hn : 1 ≤ n) (H : shiftedDeterminantCheck k n = true) :
    ∀ z : ℤ, (k.factorial : ℝ) * oddZeta 1 ≠ (z : ℝ) := by
  have h := E n hn
  apply Zeta3RationalInterval.shiftedCheck_sound (oddZeta 1) k.factorial
    (lowerDen n) (upperDen n) (root n).num (root n).den
  · simpa only [Rat.cast_def] using h.1
  · simpa only [Rat.cast_def] using h.2
  · exact H

theorem ne_rat_of_shiftedDeterminantCheck (E : StrictDeterminantEnclosure)
    (k n : ℕ) (hn : 1 ≤ n) (H : shiftedDeterminantCheck k n = true)
    (q : ℚ) (hq : q.den ≤ k) : oddZeta 1 ≠ (q : ℝ) := by
  obtain ⟨z, hz⟩ := FactorialSeparation.rational_factorial_integer q k hq
  intro he
  apply shiftedDeterminantCheck_sound E k n hn H z
  rw [he]
  exact hz

def shiftedDiagonalCheck (k : ℕ) : Bool :=
  shiftedDeterminantCheck k k.factorial

theorem shiftedDiagonalCheck_sound (E : StrictDeterminantEnclosure)
    (k : ℕ) (H : shiftedDiagonalCheck k = true) :
    ∀ z : ℤ, (k.factorial : ℝ) * oddZeta 1 ≠ (z : ℝ) :=
  shiftedDeterminantCheck_sound E k k.factorial
    (Nat.one_le_of_lt (Nat.factorial_pos k)) H

/-- OPEN arithmetic obligation for the same actual determinant roots. -/
def CofinalDualCertificate : Prop :=
  ∀ N : ℕ, ∃ k n : ℕ, N ≤ k ∧ 1 ≤ n ∧ dualDeterminantCheck k n = true

/-- The stricter diagonal specialization is also an unproved arithmetic input. -/
def CofinalDiagonalDualCertificate : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ diagonalCheck k = true

/-- OPEN arithmetic obligation for general shifted admission. Removing
the budget does not establish occurrence of passing actual residues. -/
def CofinalShiftedCertificate : Prop :=
  ∀ N : ℕ, ∃ k n : ℕ, N ≤ k ∧ 1 ≤ n ∧ shiftedDeterminantCheck k n = true

def CofinalDiagonalShiftedCertificate : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ shiftedDiagonalCheck k = true

theorem ZETA3_IRRATIONAL_OF_COFINAL_DUAL_CERTIFICATE
    (E : StrictDeterminantEnclosure) (G : CofinalDualCertificate) :
    Irrational (oddZeta 1) := by
  classical
  by_contra hn
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hn
  obtain ⟨k, n, hk, hnpos, hc⟩ := G q.den
  exact ne_rat_of_dualDeterminantCheck E k n hnpos hc q hk hq

theorem ZETA3_IRRATIONAL_OF_COFINAL_DIAGONAL_DUAL_CERTIFICATE
    (E : StrictDeterminantEnclosure) (G : CofinalDiagonalDualCertificate) :
    Irrational (oddZeta 1) := by
  apply ZETA3_IRRATIONAL_OF_COFINAL_DUAL_CERTIFICATE E
  intro N
  obtain ⟨k, hk, hcheck⟩ := G N
  exact ⟨k, k.factorial, hk, Nat.one_le_of_lt (Nat.factorial_pos k), hcheck⟩

theorem ZETA3_IRRATIONAL_OF_COFINAL_SHIFTED_CERTIFICATE
    (E : StrictDeterminantEnclosure) (G : CofinalShiftedCertificate) :
    Irrational (oddZeta 1) := by
  classical
  by_contra hn
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hn
  obtain ⟨k, n, hk, hnpos, hc⟩ := G q.den
  exact ne_rat_of_shiftedDeterminantCheck E k n hnpos hc q hk hq

theorem ZETA3_IRRATIONAL_OF_COFINAL_DIAGONAL_SHIFTED_CERTIFICATE
    (E : StrictDeterminantEnclosure) (G : CofinalDiagonalShiftedCertificate) :
    Irrational (oddZeta 1) := by
  apply ZETA3_IRRATIONAL_OF_COFINAL_SHIFTED_CERTIFICATE E
  intro N
  obtain ⟨k, hk, hcheck⟩ := G N
  exact ⟨k, k.factorial, hk, Nat.one_le_of_lt (Nat.factorial_pos k), hcheck⟩

end
end AttackOnZeta.Zeta3DualCertificate
