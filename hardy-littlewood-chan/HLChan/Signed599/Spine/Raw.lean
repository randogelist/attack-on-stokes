import HLChan.Signed599.Spine.Sums
import HLChan.Signed599.Spine.Index
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The row after rule A and its two square means before any pair masks. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.Signed599

/-- Every local factor is intact, including the unit and compatibility
conditions at primes outside the conductor. -/
def rawKernel (b : ℕ) (xs : List ℕ) (u : Label) : ℚ :=
  ∏ l ∈ (lcmList u.1).primeFactors,
    exFactor b u.2.2 u.2.1 xs u.1 ∅ ∅ ∅ l

/-- The §138 row Y = zᵃ. Its input list consists of the earlier
positions in order, and b is the common maximum. -/
def rawRow (i N b : ℕ) (xs : List ℕ) : ℚ :=
  if patternOK (order i) b xs then
    ∑ u ∈ labels i (order i) (lengthX i N) (widthB i N) b,
      labelWeight (root i N) u * rawKernel b xs u
  else 0

/-- Squared width norm of Y. Splitting at position d−1 gives a unique
fixed and free list for each ordering of the earlier shifts. Each set
occurs (k−1)! times, so the additional factor k gives the k! normalization. -/
def rawEnergy (i N : ℕ) : ℚ :=
  let k := order i
  let d := prescribed i
  let B := widthB i N
  (k : ℚ) * (∑ b ∈ Finset.Icc 1 B,
    ∑ fixed ∈ words (d - 1) (Finset.Ico 1 b),
      ∑ u ∈ words (k - d) (Finset.Ico 1 b),
        (rawRow i N b (fixed ++ u)) ^ 2) / (B : ℚ) ^ k

/-- Equation (526). The free list is summed before squaring.
The outer and inner denominators give the single power 2k−d. -/
def projected (i N : ℕ) : ℚ :=
  let k := order i
  let d := prescribed i
  let B := widthB i N
  (∑ b ∈ Finset.Icc 1 B,
    ∑ fixed ∈ words (d - 1) (Finset.Ico 1 b),
      (∑ u ∈ words (k - d) (Finset.Ico 1 b),
        rawRow i N b (fixed ++ u)) ^ 2) / (B : ℚ) ^ (2 * k - d)

theorem raw_square_expand (S : Finset (List ℕ)) (F : List ℕ → ℚ) :
    (∑ u ∈ S, F u) ^ 2 = ∑ u ∈ S, ∑ v ∈ S, F u * F v := by
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]

/-- Explicit pair expansion before restricting the shifts, labels or anchors. -/
theorem projected_eq_pairs (i N : ℕ) :
    projected i N =
      (∑ b ∈ Finset.Icc 1 (widthB i N),
        ∑ fixed ∈ words (prescribed i - 1) (Finset.Ico 1 b),
          ∑ left ∈ words (order i - prescribed i) (Finset.Ico 1 b),
            ∑ right ∈ words (order i - prescribed i) (Finset.Ico 1 b),
              rawRow i N b (fixed ++ left) * rawRow i N b (fixed ++ right)) /
        (widthB i N : ℚ) ^ (2 * order i - prescribed i) := by
  simp only [projected, raw_square_expand]

theorem rawEnergy_nonneg (i N : ℕ) : 0 ≤ rawEnergy i N := by
  dsimp only [rawEnergy]
  refine div_nonneg (mul_nonneg (Nat.cast_nonneg _) ?_) (pow_nonneg (Nat.cast_nonneg _) _)
  apply Finset.sum_nonneg
  intro b _
  apply Finset.sum_nonneg
  intro fixed _
  apply Finset.sum_nonneg
  intro u _
  exact sq_nonneg _

theorem projected_nonneg (i N : ℕ) : 0 ≤ projected i N := by
  dsimp only [projected]
  refine div_nonneg ?_ (pow_nonneg (Nat.cast_nonneg _) _)
  apply Finset.sum_nonneg
  intro b _
  apply Finset.sum_nonneg
  intro fixed _
  exact sq_nonneg _

theorem raw_words_card (n : ℕ) (S : Finset ℕ) :
    (words n S).card ≤ S.card ^ n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    have hsub : words (n + 1) S ⊆
        (S ×ˢ words n S).image (fun z => z.1 :: z.2) := by
      intro xs hx
      rw [words, Finset.mem_biUnion] at hx
      obtain ⟨a, ha, hx'⟩ := hx
      obtain ⟨ys, hy, rfl⟩ := Finset.mem_image.mp hx'
      exact Finset.mem_image.mpr ⟨(a, ys), Finset.mem_product.mpr ⟨ha, hy⟩, rfl⟩
    refine ((Finset.card_le_card hsub).trans Finset.card_image_le).trans ?_
    rw [Finset.card_product, pow_succ, Nat.mul_comm (S.card ^ n)]
    exact Nat.mul_le_mul_left S.card ih

/-- Cauchy's inequality for the free slots, including an empty alphabet. -/
theorem raw_free_cauchy {b B : ℕ} (hb : b ≤ B) (n : ℕ) (F : List ℕ → ℚ) :
    (∑ u ∈ words n (Finset.Ico 1 b), F u) ^ 2 ≤
      (B : ℚ) ^ n * ∑ u ∈ words n (Finset.Ico 1 b), (F u) ^ 2 := by
  let S := words n (Finset.Ico 1 b)
  have hsub : Finset.Ico 1 b ⊆ Finset.range B := by
    intro x hx
    exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hx).2 hb)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_range] at hc
  have hsize : S.card ≤ B ^ n :=
    (raw_words_card n (Finset.Ico 1 b)).trans (Nat.pow_le_pow_left hc n)
  have hrat : (S.card : ℚ) ≤ (B : ℚ) ^ n := by exact_mod_cast hsize
  have hcs : (∑ u ∈ S, F u) ^ 2 ≤ (S.card : ℚ) * ∑ u ∈ S, (F u) ^ 2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
      using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℚ)) F
  exact hcs.trans (mul_le_mul_of_nonneg_right hrat
    (Finset.sum_nonneg fun u _ => sq_nonneg (F u)))

private theorem raw_normalize (B k d : ℕ) (U V : ℚ)
    (hB : 1 ≤ B) (hk : 1 ≤ k) (hd : d ≤ k)
    (hv : 0 ≤ V) (hu : U ≤ (B : ℚ) ^ (k - d) * V) :
    U / (B : ℚ) ^ (2 * k - d) ≤ (k : ℚ) * V / (B : ℚ) ^ k := by
  have hp : 0 < (B : ℚ) := by exact_mod_cast (show 0 < B from hB)
  have hk' : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hvk : V ≤ (k : ℚ) * V := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hk' hv
  have he : 2 * k - d = (k - d) + k := by omega
  rw [div_le_div_iff₀ (pow_pos hp (2 * k - d)) (pow_pos hp k)]
  refine (mul_le_mul_of_nonneg_right
    (hu.trans (mul_le_mul_of_nonneg_left hvk (pow_pos hp (k - d)).le))
    (pow_pos hp k).le).trans_eq ?_
  rw [he, pow_add]
  ring

/-- The projection (526) is bounded by the full squared width norm. -/
theorem projected_le_rawEnergy (i N : ℕ) : projected i N ≤ rawEnergy i N := by
  dsimp only [projected, rawEnergy]
  refine raw_normalize (widthB i N) (order i) (prescribed i) _ _
    (widthB_range i N).1 (by unfold order; omega) (Nat.sqrt_le_self (order i)) ?_ ?_
  · apply Finset.sum_nonneg
    intro b _
    apply Finset.sum_nonneg
    intro fixed _
    apply Finset.sum_nonneg
    intro u _
    exact sq_nonneg _
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b hb
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro fixed _
    exact raw_free_cauchy (Finset.mem_Icc.mp hb).2 (order i - prescribed i)
      (fun u => rawRow i N b (fixed ++ u))

end MasterPackage.HardyLittlewood.Signed599
end
