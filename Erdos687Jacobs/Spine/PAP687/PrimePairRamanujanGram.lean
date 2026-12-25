import Spine.PAP687.PrimeRamanujanIncidence

/-!
PAP-687 prelean: D180 exact diagonal/off-diagonal prime-pair
Ramanujan Gram formulas (R3)-(R4).

The off-diagonal CRT center is retained as a pair of local
residues. Its identification with a single residue modulo pq
is handled by the squarefree CRT adapter.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

/-- Normalized prime Ramanujan column c_p(n-b)/p. -/
def normalizedPrimeColumn (p : ℕ) (b n : ℤ) : ℝ :=
  (p : ℝ)⁻¹ * primeRamanujanPacket p (n - b)

/-- Product Ramanujan packet at a pair of local CRT centers. -/
def semiprimeCRTProduct
    (p q : ℕ) (bp bq n : ℤ) : ℝ :=
  primeRamanujanPacket p (n - bp) *
    primeRamanujanPacket q (n - bq)

/-- The off-diagonal selected-column Gram is exactly the
semiprime Ramanujan product sum with its 1/(pq) factor. -/
theorem primePairGram_offdiag
    (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (S : Finset ℤ) (bp bq : ℤ) :
    (∑ n ∈ S,
      normalizedPrimeColumn p bp n *
        normalizedPrimeColumn q bq n) =
      ((p : ℝ) * q)⁻¹ *
        ∑ n ∈ S, semiprimeCRTProduct p q bp bq n := by
  classical
  unfold normalizedPrimeColumn semiprimeCRTProduct
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  ext n
  ring

/-- Prime Ramanujan square identity c_p(t)^2=(p-1)+(p-2)c_p(t). -/
theorem primeRamanujanPacket_sq
    (p : ℕ) (hp : 1 ≤ p) (t : ℤ) :
    (primeRamanujanPacket p t) ^ 2 =
      ((p : ℝ) - 1) + ((p : ℝ) - 2) *
        primeRamanujanPacket p t := by
  unfold primeRamanujanPacket
  by_cases h : (p : ℤ) ∣ t <;> simp [h] <;> ring

/-- Exact D180 diagonal Gram formula (R4). -/
theorem primePairGram_diag
    (p : ℕ) (hp : 1 ≤ p) (S : Finset ℤ) (b : ℤ) :
    (∑ n ∈ S, (normalizedPrimeColumn p b n) ^ 2) =
      (((p : ℝ) - 1) * (S.card : ℝ) +
        ((p : ℝ) - 2) *
          (∑ n ∈ S, primeRamanujanPacket p (n - b))) /
        (p : ℝ) ^ 2 := by
  classical
  unfold normalizedPrimeColumn
  simp_rw [mul_pow]
  have hsum := Finset.sum_congr rfl (fun n hn =>
    primeRamanujanPacket_sq p hp (n - b))
  simp only [Finset.sum_mul, Finset.sum_add_distrib] at hsum
  rw [hsum]
  simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  ring

end Erdos687Jacobs.Spine.PAP687
