import HLChan.PrimeRoot.Spine.Transfer

/-! The two squared norms may be large. The required estimate is a
lower bound on their signed pairing with precisely the same multiplicities. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open MasterPackage.HardyLittlewood.Composite194
open MasterPackage.HardyLittlewood.ChanEndpoints
open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.PrimeRoot

def pairing (k : ℕ) (U V : CellValues) (t B : ℕ) : ℚ :=
  (k.factorial : ℚ) * ∑ z ∈ cells k t B,
    (multiplicity t B z : ℚ) * (U t B z * V t B z)

def mixed (k t B : ℕ) : ℚ := pairing k (correctionValues k) (deficitValues k) t B

def separate (k t B : ℕ) : ℚ :=
  cellEnergy k (correctionValues k) t B + cellEnergy k (deficitValues k) t B

theorem polarization (k t B : ℕ) :
    cellEnergy k (balanceValues k) t B = separate k t B - 2 * mixed k t B := by
  let C := correctionValues k t B
  let D := deficitValues k t B
  let w (z : Cell) : ℚ := multiplicity t B z
  have he : (∑ z ∈ cells k t B, w z * (C z - D z) ^ 2) =
      ∑ z ∈ cells k t B, ((w z * C z ^ 2 + w z * D z ^ 2) -
        (w z * (C z * D z) + w z * (C z * D z))) := by
    refine Finset.sum_congr rfl ?_
    intro z _
    ring
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at he
  change (k.factorial : ℚ) * (∑ z ∈ cells k t B, w z * (C z - D z) ^ 2) =
    (k.factorial : ℚ) * (∑ z ∈ cells k t B, w z * C z ^ 2) +
    (k.factorial : ℚ) * (∑ z ∈ cells k t B, w z * D z ^ 2) -
    2 * ((k.factorial : ℚ) * (∑ z ∈ cells k t B, w z * (C z * D z)))
  rw [he]
  ring

/-- All exponents, uniform in the dyadic width. The pairing may have either sign. -/
def MixedAt (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → 2 ≤ t →
    ∀ B : ℕ, 1 ≤ B → B ≤ t ^ 2 → IsDyadic B →
      (separate k t B : ℝ) - A * ((t : ℝ) ^ 2) ^ (1 + ε) * (B : ℝ) ^ k ≤
        2 * (mixed k t B : ℝ)

def ROOT_MIXED : Prop := ∀ k : ℕ, 2 ≤ k → MixedAt k

private theorem mixed_at_width {k : ℕ} (hk : 2 ≤ k) (t B : ℕ) (L : ℝ) :
    (separate k t B : ℝ) - L ≤ 2 * (mixed k t B : ℝ) ↔
      mass k B (extendQ k (balanceValues k) t B) ≤ L := by
  rw [← cellEnergy_cast hk, polarization, Rat.cast_sub, Rat.cast_mul]
  push_cast
  constructor <;> intro h <;> linarith only [h]

theorem mixed_iff_balance_order {k : ℕ} (hk : 2 ≤ k) : MixedAt k ↔ BalanceAt k := by
  rw [BalanceAt, cell_quotient hk]
  constructor
  · intro h ε he
    obtain ⟨A, hA, N, hu⟩ := h ε he
    refine ⟨A, hA, N, ?_⟩
    intro t hn ht B hB hb hd
    exact (mixed_at_width hk t B _).mp (hu t hn ht B hB hb hd)
  · intro h ε he
    obtain ⟨A, hA, N, hu⟩ := h ε he
    refine ⟨A, hA, N, ?_⟩
    intro t hn ht B hB hb hd
    exact (mixed_at_width hk t B _).mpr (hu t hn ht B hB hb hd)

theorem ROOT_MIXED_IFF_BALANCE : ROOT_MIXED ↔ ROOT_BALANCE :=
  ⟨fun h k hk => (mixed_iff_balance_order hk).mp (h k hk),
   fun h k hk => (mixed_iff_balance_order hk).mpr (h k hk)⟩

/-- The order-two cell has two translates and two orderings. -/
theorem twin_energy {t : ℕ} (ht : 5 ≤ t) :
    cellEnergy 2 (balanceValues 2) t 4 =
      4 * (correction 2 t {0, 2} - deficit 2 t {0, 2}) ^ 2 := by
  have hm : Composite194.multiplicity t 4 ({2}, 0) = 2 := by
    change min t (4 - Composite194.diameter {2} - 0 * t) = 2
    simp [Composite194.diameter, min_eq_right (show 2 ≤ t by omega)]
  have hs : representative t ({2}, 0) = {0, 2} := by
    simp [representative, pack, baseIndex]
  rw [cellEnergy, twin_cells ht, Finset.sum_singleton, hm,
    show Nat.factorial 2 = 2 by decide, balanceValues, correctionValues, deficitValues, hs]
  push_cast
  ring

end MasterPackage.HardyLittlewood.PrimeRoot
