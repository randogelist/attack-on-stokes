import FrontierArchive.Deployment.Dynamics

/-
Quantitative extraction from a verified ranking.

`bitLength` counts binary digits after the leading one. Ternary
normalization adds at most two such digits. Consequently the natural
potential 2 * rank + bitLength falls at every shortcut Collatz step
before the first visit to one, including even steps and row exits.
-/

namespace CollatzFiniteWitness

def bitLength : Binary → Nat
  | .one => 0
  | .bit0 b => bitLength b + 1
  | .bit1 b => bitLength b + 1

theorem binaryWord_length (b : Binary) :
    (binaryWord b).length = bitLength b + 1 := by
  induction b with
  | one => rfl
  | bit0 b ih =>
      simp only [binaryWord, bitLength, List.length_append,
        List.length_cons, List.length_nil, ih]
  | bit1 b ih =>
      simp only [binaryWord, bitLength, List.length_append,
        List.length_cons, List.length_nil, ih]

theorem closedWord_length (b : Binary) :
    (closedWord b).length = bitLength b + 2 := by
  simp only [closedWord, List.length_append, binaryWord_length,
    List.length_cons, List.length_nil] <;> omega

theorem binaryValue_pos (b : Binary) : 0 < binaryValue b := by
  induction b with
  | one => decide
  | bit0 b ih =>
      simp only [binaryValue]
      omega
  | bit1 b ih =>
      simp only [binaryValue]
      omega

theorem pow_bitLength_le_value (b : Binary) :
    2 ^ bitLength b ≤ binaryValue b := by
  induction b with
  | one => simp [bitLength, binaryValue]
  | bit0 b ih =>
      simp only [bitLength, binaryValue, Nat.pow_succ]
      omega
  | bit1 b ih =>
      simp only [bitLength, binaryValue, Nat.pow_succ]
      omega

theorem binaryValue_lt_pow_bitLength_succ (b : Binary) :
    binaryValue b < 2 ^ (bitLength b + 1) := by
  induction b with
  | one => decide
  | bit0 b ih =>
      simp only [bitLength, binaryValue, Nat.pow_succ] at *
      omega
  | bit1 b ih =>
      simp only [bitLength, binaryValue, Nat.pow_succ] at *
      omega

theorem bitLength_lt_of_value_lt_pow (b : Binary) (L : Nat)
    (h : binaryValue b < 2 ^ L) : bitLength b < L := by
  induction L generalizing b with
  | zero =>
      have hp := binaryValue_pos b
      simp only [Nat.pow_zero] at h
      omega
  | succ L ih =>
      cases b with
      | one =>
          simp only [bitLength]
          omega
      | bit0 b =>
          have hb : binaryValue b < 2 ^ L := by
            simp only [binaryValue, Nat.pow_succ] at h
            omega
          have hl := ih b hb
          simp only [bitLength]
          omega
      | bit1 b =>
          have hb : binaryValue b < 2 ^ L := by
            simp only [binaryValue, Nat.pow_succ] at h
            omega
          have hl := ih b hb
          simp only [bitLength]
          omega

theorem bitLength_le_of_value_lt_pow (b : Binary) (L : Nat)
    (h : binaryValue b < 2 ^ L) : bitLength b ≤ L :=
  Nat.le_of_lt (bitLength_lt_of_value_lt_pow b L h)

theorem normalize_bitLength (b : Binary) (j : TriDigit) :
    bitLength (normalize b j) ≤ bitLength b + 2 := by
  induction b generalizing j with
  | one =>
      cases j <;> decide
  | bit0 b ih =>
      have h0 := ih TriDigit.zero
      have h1 := ih TriDigit.one
      cases j <;> simp only [normalize, bitLength] <;> omega
  | bit1 b ih =>
      have h1 := ih TriDigit.one
      have h2 := ih TriDigit.two
      cases j <;> simp only [normalize, bitLength] <;> omega

def potential (ranking : Ranking) (b : Binary) : Nat :=
  2 * ranking.rank (closedWord b) + bitLength b

theorem potential_even_lt (ranking : Ranking) (b : Binary) :
    potential ranking b < potential ranking (.bit0 b) := by
  have hr := binary_even_rank ranking b
  simp only [potential, bitLength]
  omega

theorem potential_odd_lt (ranking : Ranking) (b : Binary) :
    potential ranking (normalize b .two) < potential ranking (.bit1 b) := by
  have hr := binary_odd_rank ranking b
  have hl := normalize_bitLength b TriDigit.two
  simp only [potential, bitLength]
  omega

theorem ranking_time_bound_aux (ranking : Ranking) :
    ∀ r : Nat, ∀ b : Binary, potential ranking b ≤ r →
      ∃ k : Nat, k ≤ potential ranking b ∧ iterate T k (binaryValue b) = 1 := by
  intro r
  refine Nat.strongRecOn r ?_
  intro r ihr b hr
  cases b with
  | one =>
      exact ⟨0, Nat.zero_le _, rfl⟩
  | bit0 b =>
      have hc := potential_even_lt ranking b
      have hcr : potential ranking b < r := Nat.lt_of_lt_of_le hc hr
      obtain ⟨k, hk, hit⟩ :=
        ihr (potential ranking b) hcr b (Nat.le_refl _)
      refine ⟨k + 1, ?_, ?_⟩
      · omega
      · simpa only [iterate, binaryValue, T_even] using hit
  | bit1 b =>
      have hc := potential_odd_lt ranking b
      have hcr : potential ranking (normalize b .two) < r :=
        Nat.lt_of_lt_of_le hc hr
      obtain ⟨k, hk, hit⟩ :=
        ihr (potential ranking (normalize b .two)) hcr
          (normalize b .two) (Nat.le_refl _)
      refine ⟨k + 1, ?_, ?_⟩
      · omega
      · simpa only [iterate, binaryValue, T_odd, normalize_value, triValue]
          using hit

/-- A verified ranking bounds total shortcut steps, not only odd steps. -/
theorem ranking_time_bound (ranking : Ranking) (b : Binary) :
    ∃ k : Nat, k ≤ potential ranking b ∧ iterate T k (binaryValue b) = 1 :=
  ranking_time_bound_aux ranking (potential ranking b) b (Nat.le_refl _)

/-- The finite block cutoff bounds the extra binary-length term. -/
theorem ranking_time_bound_below_pow (ranking : Ranking) (b : Binary)
    (L : Nat) (h : binaryValue b < 2 ^ L) :
    ∃ k : Nat, k ≤ 2 * ranking.rank (closedWord b) + L ∧
      iterate T k (binaryValue b) = 1 := by
  obtain ⟨k, hk, hit⟩ := ranking_time_bound ranking b
  have hl := bitLength_le_of_value_lt_pow b L h
  refine ⟨k, ?_, hit⟩
  simp only [potential] at hk
  omega

end CollatzFiniteWitness
