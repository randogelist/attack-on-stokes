import Spine.PAP687.PrimePairRamanujanGram
import Spine.PAP687.SemiprimeCRTAdapter

/-!
PAP-687 prelean: convert the diagonal Ramanujan sum into the
selected-residue occupancy count from D179/R4.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

/-- Number of elements of S in the selected residue class modulo p. -/
def primeOccupancy (p : ℕ) (S : Finset ℤ) (b : ℤ) : ℕ :=
  (S.filter fun n => (p : ℤ) ∣ n - b).card

/-- The Ramanujan packet sum is p times the occupancy minus N. -/
theorem primeRamanujan_sum_eq_occupancy
    (p : ℕ) (S : Finset ℤ) (b : ℤ) :
    (∑ n ∈ S, primeRamanujanPacket p (n - b)) =
      (p : ℝ) * (primeOccupancy p S b : ℝ) - (S.card : ℝ) := by
  classical
  unfold primeOccupancy
  simp_rw [primeRamanujanPacket_eq_indicator]
  simp [intDivIndicator, Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]

/-- D179/R4 diagonal Gram formula in occupancy notation. -/
theorem primePairGram_diag_eq_occupancy
    (p : ℕ) (hp : 1 ≤ p) (S : Finset ℤ) (b : ℤ) :
    (∑ n ∈ S, (normalizedPrimeColumn p b n) ^ 2) =
      (primeOccupancy p S b : ℝ) * (1 - 2 / (p : ℝ)) +
        (S.card : ℝ) / (p : ℝ) ^ 2 := by
  rw [primePairGram_diag p hp S b,
    primeRamanujan_sum_eq_occupancy]
  have hp0 : (p : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : p ≠ 0)
  field_simp [hp0]
  ring

end Erdos687Jacobs.Spine.PAP687
