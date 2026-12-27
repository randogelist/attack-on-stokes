import HLChan.PrimeRoot.Spine.Polarization

/-! A nonnegative expression for the error via the ordered sum of
squared two-by-two minors. We include the case of zero total energy. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open MasterPackage.HardyLittlewood.Composite194
open MasterPackage.HardyLittlewood.ChanEndpoints
open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.PrimeRoot

private theorem sum_pair (Z : Finset Cell) (f g : Cell → ℚ) :
    (∑ i ∈ Z, f i) * (∑ j ∈ Z, g j) = ∑ i ∈ Z, ∑ j ∈ Z, f i * g j := by
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]

private theorem lagrange_sum (Z : Finset Cell) (w C D : Cell → ℚ) :
    (∑ i ∈ Z, ∑ j ∈ Z,
      w i * w j * (C i * D j - C j * D i) ^ 2) =
    2 * ((∑ i ∈ Z, w i * C i ^ 2) * (∑ i ∈ Z, w i * D i ^ 2) -
      (∑ i ∈ Z, w i * (C i * D i)) ^ 2) := by
  let a := fun i => w i * C i ^ 2
  let b := fun i => w i * D i ^ 2
  let r := fun i => w i * (C i * D i)
  calc
    _ = (∑ i ∈ Z, a i) * (∑ j ∈ Z, b j) + (∑ i ∈ Z, b i) * (∑ j ∈ Z, a j) -
        ((∑ i ∈ Z, r i) * (∑ j ∈ Z, r j) + (∑ i ∈ Z, r i) * (∑ j ∈ Z, r j)) := by
      rw [sum_pair Z a b, sum_pair Z b a, sum_pair Z r r]
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_congr rfl ?_
      intro j _
      unfold a b r
      ring
    _ = _ := by unfold a b r; ring

/-- Ordered pairs, including the zero diagonal. Each weight includes a factorial. -/
def minorMass (k t B : ℕ) : ℚ :=
  (k.factorial : ℚ) ^ 2 *
    ∑ i ∈ cells k t B, ∑ j ∈ cells k t B,
      (multiplicity t B i : ℚ) * (multiplicity t B j : ℚ) *
      (correctionValues k t B i * deficitValues k t B j -
        correctionValues k t B j * deficitValues k t B i) ^ 2

theorem minorMass_nonneg (k t B : ℕ) : 0 ≤ minorMass k t B := by
  unfold minorMass
  refine mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => ?_)
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _)

theorem twin_minor_zero {t : ℕ} (ht : 5 ≤ t) : minorMass 2 t 4 = 0 := by
  simp [minorMass, twin_cells ht]

theorem lagrange (k t B : ℕ) :
    minorMass k t B =
      2 * (cellEnergy k (correctionValues k) t B * cellEnergy k (deficitValues k) t B -
        mixed k t B ^ 2) := by
  rw [minorMass, lagrange_sum (cells k t B) (fun z => (multiplicity t B z : ℚ))
    (correctionValues k t B) (deficitValues k t B)]
  unfold cellEnergy mixed pairing
  ring

def pairSquares (k t B : ℕ) : ℚ :=
  (cellEnergy k (correctionValues k) t B - mixed k t B) ^ 2 +
    (cellEnergy k (deficitValues k) t B - mixed k t B) ^ 2 + minorMass k t B

theorem pairSquares_eq (k t B : ℕ) :
    pairSquares k t B = separate k t B * cellEnergy k (balanceValues k) t B := by
  rw [pairSquares, lagrange, polarization, separate]
  ring

theorem balance_le (k t B : ℕ) :
    cellEnergy k (balanceValues k) t B ≤ 2 * separate k t B := by
  unfold separate cellEnergy balanceValues
  calc
    _ ≤ (k.factorial : ℚ) * ∑ z ∈ cells k t B,
        (2 * ((multiplicity t B z : ℚ) * (correctionValues k t B z) ^ 2) +
         2 * ((multiplicity t B z : ℚ) * (deficitValues k t B z) ^ 2)) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (Nat.cast_nonneg _)
      intro z _
      have h := mul_nonneg (Nat.cast_nonneg (multiplicity t B z) : (0 : ℚ) ≤ _)
        (sq_nonneg (correctionValues k t B z + deficitValues k t B z))
      nlinarith only [h]
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring

/-- Rational division returns zero at zero. The squared error then also vanishes. -/
def pairRatio (k t B : ℕ) : ℚ := pairSquares k t B / separate k t B

theorem pairRatio_eq (k t B : ℕ) :
    pairRatio k t B = cellEnergy k (balanceValues k) t B := by
  rw [pairRatio, pairSquares_eq]
  by_cases h : separate k t B = 0
  · have hb := balance_le k t B
    rw [h, mul_zero] at hb
    have hl : 0 ≤ cellEnergy k (balanceValues k) t B := by
      unfold cellEnergy
      exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    rw [h, zero_mul, div_zero]
    exact le_antisymm hl hb
  · exact (div_eq_iff h).mpr (mul_comm _ _)

/-- The small-energy range needs no information on the signed pairing. -/
theorem small_energy {k t B : ℕ} {L : ℚ} (h : 2 * separate k t B ≤ L) :
    cellEnergy k (balanceValues k) t B ≤ L :=
  (balance_le k t B).trans h

def ROOT_MINORS : Prop := ∀ k : ℕ, 2 ≤ k → QuotientBound k (pairRatio k)

theorem ROOT_MINORS_IFF_BALANCE : ROOT_MINORS ↔ ROOT_BALANCE := by
  have he (k : ℕ) : pairRatio k = cellEnergy k (balanceValues k) :=
    funext fun t => funext fun B => pairRatio_eq k t B
  simp only [ROOT_MINORS, he, ROOT_BALANCE, BalanceAt]

end MasterPackage.HardyLittlewood.PrimeRoot
