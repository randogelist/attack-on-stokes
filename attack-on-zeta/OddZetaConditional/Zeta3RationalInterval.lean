import Mathlib.Tactic

/-!
# Exact admission of strict rational intervals

The checker uses the rational lower endpoint itself. It therefore permits
any number of integer crossings relative to an earlier approximant; its
only width restriction is the literal successful integer inequality.

The shifted specialization uses (U/V + 1/S, U/V + 1/T). Neither an actual
zeta enclosure nor cofinal success is supplied by this finite soundness
theorem. Prepared source only; native acceptance is unobserved.
-/

set_option autoImplicit false

namespace AttackOnZeta.Zeta3RationalInterval

/-- Valid parameters and room for the entire strict interval. -/
def RawConditions (F A B : ℕ) (U : ℤ) (V : ℕ) : Prop :=
  0 < F ∧ 0 < A ∧ 0 < B ∧ 0 < V ∧
    (B : ℤ) * (((F : ℤ) * U) % (V : ℤ)) +
      (F : ℤ) * (A : ℤ) * (V : ℤ) ≤ (B : ℤ) * (V : ℤ)

instance (F A B : ℕ) (U : ℤ) (V : ℕ) :
    Decidable (RawConditions F A B U V) := by
  unfold RawConditions
  infer_instance

def rawCheck (F A B : ℕ) (U : ℤ) (V : ℕ) : Bool :=
  decide (RawConditions F A B U V)

theorem rawCheck_iff (F A B : ℕ) (U : ℤ) (V : ℕ) :
    rawCheck F A B U V = true ↔ RawConditions F A B U V := by
  simp [rawCheck]

noncomputable section

/-- Equality in the arithmetic margin is allowed because both real
endpoints of the input interval are strict. -/
theorem rawCheck_cell (x : ℝ) (F A B : ℕ) (U : ℤ) (V : ℕ)
    (hl : (U : ℝ) / (V : ℝ) < x)
    (hu : x < (U : ℝ) / (V : ℝ) + (A : ℝ) / (B : ℝ))
    (H : rawCheck F A B U V = true) :
    ∃ b : ℤ, (b : ℝ) < (F : ℝ) * x ∧ (F : ℝ) * x < (b : ℝ) + 1 := by
  obtain ⟨hFN, _hAN, hBN, hVN, hsmall⟩ := (rawCheck_iff F A B U V).mp H
  have hF : 0 < (F : ℝ) := by exact_mod_cast hFN
  have hB : 0 < (B : ℝ) := by exact_mod_cast hBN
  have hV : 0 < (V : ℝ) := by exact_mod_cast hVN
  have hVI : 0 < (V : ℤ) := by exact_mod_cast hVN
  let b : ℤ := ((F : ℤ) * U) / (V : ℤ)
  let R : ℤ := ((F : ℤ) * U) % (V : ℤ)
  have hsplit : b * (V : ℤ) + R = (F : ℤ) * U :=
    Int.ediv_mul_add_emod ((F : ℤ) * U) (V : ℤ)
  have hR0I : 0 ≤ R := Int.emod_nonneg _ hVI.ne'
  have hR0 : 0 ≤ (R : ℝ) := by exact_mod_cast hR0I
  have hsplitR : (b : ℝ) * (V : ℝ) + (R : ℝ) =
      (F : ℝ) * (U : ℝ) := by exact_mod_cast hsplit
  have hsmallR : (B : ℝ) * (R : ℝ) +
      (F : ℝ) * (A : ℝ) * (V : ℝ) ≤ (B : ℝ) * (V : ℝ) := by
    change (B : ℤ) * R + (F : ℤ) * (A : ℤ) * (V : ℤ) ≤
      (B : ℤ) * (V : ℤ) at hsmall
    exact_mod_cast hsmall
  have hread : (F : ℝ) * ((U : ℝ) / (V : ℝ)) =
      (b : ℝ) + (R : ℝ) / (V : ℝ) := by
    field_simp [hV.ne']
    nlinarith only [hsplitR]
  have hgap : (R : ℝ) / (V : ℝ) +
      (F : ℝ) * (A : ℝ) / (B : ℝ) ≤ 1 := by
    calc
      _ = ((R : ℝ) * (B : ℝ) + (F : ℝ) * (A : ℝ) * (V : ℝ)) /
          ((V : ℝ) * (B : ℝ)) := by
        field_simp [hV.ne', hB.ne'] <;> ring
      _ ≤ 1 := (div_le_iff₀ (mul_pos hV hB)).2 (by
        nlinarith only [hsmallR])
  have hlo : (b : ℝ) < (F : ℝ) * x := by
    have h := mul_lt_mul_of_pos_left hl hF
    rw [hread] at h
    have hr := div_nonneg hR0 hV.le
    linarith
  have hupper : (F : ℝ) * x <
      (b : ℝ) + (R : ℝ) / (V : ℝ) +
        (F : ℝ) * (A : ℝ) / (B : ℝ) := by
    calc
      _ < (F : ℝ) * ((U : ℝ) / (V : ℝ) + (A : ℝ) / (B : ℝ)) :=
        mul_lt_mul_of_pos_left hu hF
      _ = _ := by rw [mul_add, hread]; ring
  exact ⟨b, hlo, by linarith⟩

theorem rawCheck_sound (x : ℝ) (F A B : ℕ) (U : ℤ) (V : ℕ)
    (hl : (U : ℝ) / (V : ℝ) < x)
    (hu : x < (U : ℝ) / (V : ℝ) + (A : ℝ) / (B : ℝ))
    (H : rawCheck F A B U V = true) :
    ∀ z : ℤ, (F : ℝ) * x ≠ (z : ℝ) := by
  obtain ⟨b, hlo, hhi⟩ := rawCheck_cell x F A B U V hl hu H
  intro z hz
  rw [hz] at hlo hhi
  have hloI : b < z := by exact_mod_cast hlo
  have hhiI : z < b + 1 := by exact_mod_cast hhi
  omega

/-- Shift the actual rational endpoint before taking its remainder.
The valid width is (S-T)/(S*T); no F ≤ T guard is needed. -/
def shiftedCheck (F S T : ℕ) (U : ℤ) (V : ℕ) : Bool :=
  rawCheck F (S - T) (S * T) (U * (S : ℤ) + (V : ℤ)) (V * S)

/-- The shortened integer form follows by cancelling the positive S. -/
theorem shiftedCheck_iff (F S T : ℕ) (U : ℤ) (V : ℕ)
    (hF : 0 < F) (hT : 0 < T) (hTS : T < S) (hV : 0 < V) :
    shiftedCheck F S T U V = true ↔
      (T : ℤ) * (((F : ℤ) * (U * (S : ℤ) + (V : ℤ))) % ((V * S : ℕ) : ℤ)) +
        (F : ℤ) * (V : ℤ) * ((S - T : ℕ) : ℤ) ≤
          (S : ℤ) * (T : ℤ) * (V : ℤ) := by
  have hS : 0 < S := lt_trans hT hTS
  have hSI : 0 < (S : ℤ) := by exact_mod_cast hS
  let R : ℤ := ((F : ℤ) * (U * (S : ℤ) + (V : ℤ))) % ((V * S : ℕ) : ℤ)
  have heL : ((S * T : ℕ) : ℤ) * R +
      (F : ℤ) * ((S - T : ℕ) : ℤ) * ((V * S : ℕ) : ℤ) =
      (S : ℤ) * ((T : ℤ) * R + (F : ℤ) * (V : ℤ) * ((S - T : ℕ) : ℤ)) := by
    push_cast
    ring
  have heR : ((S * T : ℕ) : ℤ) * ((V * S : ℕ) : ℤ) =
      (S : ℤ) * ((S : ℤ) * (T : ℤ) * (V : ℤ)) := by
    push_cast
    ring
  rw [shiftedCheck, rawCheck_iff]
  constructor
  · intro H
    have h := H.2.2.2.2
    change ((S * T : ℕ) : ℤ) * R +
      (F : ℤ) * ((S - T : ℕ) : ℤ) * ((V * S : ℕ) : ℤ) ≤
        ((S * T : ℕ) : ℤ) * ((V * S : ℕ) : ℤ) at h
    rw [heL, heR] at h
    by_contra hnot
    have hstrict := mul_lt_mul_of_pos_left (lt_of_not_ge hnot) hSI
    exact (not_lt_of_ge h) hstrict
  · intro h
    refine ⟨hF, Nat.sub_pos_of_lt hTS, Nat.mul_pos hS hT,
      Nat.mul_pos hV hS, ?_⟩
    change ((S * T : ℕ) : ℤ) * R +
      (F : ℤ) * ((S - T : ℕ) : ℤ) * ((V * S : ℕ) : ℤ) ≤
        ((S * T : ℕ) : ℤ) * ((V * S : ℕ) : ℤ)
    rw [heL, heR]
    exact mul_le_mul_of_nonneg_left h hSI.le

theorem shiftedCheck_sound (x : ℝ) (F S T : ℕ) (U : ℤ) (V : ℕ)
    (hl : (U : ℝ) / (V : ℝ) + 1 / (S : ℝ) < x)
    (hu : x < (U : ℝ) / (V : ℝ) + 1 / (T : ℝ))
    (H : shiftedCheck F S T U V = true) :
    ∀ z : ℤ, (F : ℝ) * x ≠ (z : ℝ) := by
  change rawCheck F (S - T) (S * T) (U * (S : ℤ) + (V : ℤ)) (V * S) = true at H
  obtain ⟨_hF, hdiff, hST, hVS, _hsmall⟩ :=
    (rawCheck_iff F (S - T) (S * T) (U * (S : ℤ) + (V : ℤ)) (V * S)).mp H
  have hTS : T < S := by omega
  have hS : 0 < (S : ℝ) := by
    have hp : 0 < S := by omega
    exact_mod_cast hp
  have hT : 0 < (T : ℝ) := by
    have hp : 0 < T := by
      by_contra hn
      have hz : T = 0 := by omega
      simp [hz] at hST
    exact_mod_cast hp
  have hV : 0 < (V : ℝ) := by
    have hp : 0 < V := by
      by_contra hn
      have hz : V = 0 := by omega
      simp [hz] at hVS
    exact_mod_cast hp
  have hbase : ((U * (S : ℤ) + (V : ℤ) : ℤ) : ℝ) / ((V * S : ℕ) : ℝ) =
      (U : ℝ) / (V : ℝ) + 1 / (S : ℝ) := by
    push_cast
    field_simp [hV.ne', hS.ne'] <;> ring
  have hwidth : ((S - T : ℕ) : ℝ) / ((S * T : ℕ) : ℝ) =
      1 / (T : ℝ) - 1 / (S : ℝ) := by
    rw [Nat.cast_sub hTS.le, Nat.cast_mul]
    field_simp [hS.ne', hT.ne'] <;> ring
  apply rawCheck_sound x F (S - T) (S * T)
    (U * (S : ℤ) + (V : ℤ)) (V * S)
  · rw [hbase]
    exact hl
  · rw [hbase, hwidth]
    linarith only [hu]
  · exact H

/-- Exact uncertainty width for the two determinant error endpoints. -/
theorem quartic_width (x : ℝ) (hx : 0 < x) :
    1 / (x ^ 2 * (x + 1) ^ 2) - 1 / ((x + 1) ^ 2 * (x + 2) ^ 2) =
      4 / (x ^ 2 * (x + 1) * (x + 2) ^ 2) := by
  have hx1 : x + 1 ≠ 0 := by positivity
  have hx2 : x + 2 ≠ 0 := by positivity
  field_simp [hx.ne', hx1, hx2] <;> ring

end
end AttackOnZeta.Zeta3RationalInterval
