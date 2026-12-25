import Spine.PAP687.PrimePairRamanujanGram

/-!
PAP-687 prelean: semiprime CRT center and exact divisor
expansion of the off-diagonal Ramanujan packet.

The integer CRT lift is explicit data together with its two
local residue conditions. This avoids silently choosing a
representative of a CRT class.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

/-- Integer divisibility indicator, viewed in ℝ. -/
def intDivIndicator (m : ℕ) (t : ℤ) : ℝ :=
  if (m : ℤ) ∣ t then 1 else 0

/-- Prime Ramanujan packet as p times the divisibility indicator minus one. -/
theorem primeRamanujanPacket_eq_indicator
    (p : ℕ) (t : ℤ) :
    primeRamanujanPacket p t =
      (p : ℝ) * intDivIndicator p t - 1 := by
  unfold primeRamanujanPacket intDivIndicator
  by_cases h : (p : ℤ) ∣ t <;> simp [h] <;> ring

/-- Explicit CRT data for a pair of distinct prime moduli. -/
structure SemiprimeCRTData (p q : ℕ) where
  p_prime : Nat.Prime p
  q_prime : Nat.Prime q
  distinct : p ≠ q
  coprime : Nat.Coprime p q
  center : ℤ
  centerP : ℤ
  centerQ : ℤ
  joint_dvd_center : ∀ n : ℤ,
    ((p : ℤ) ∣ n - centerP ∧ (q : ℤ) ∣ n - centerQ) ↔
      ((p * q : ℤ) ∣ n - center)
  residueP : ZMod p
  residueQ : ZMod q
  center_mod_p : (center : ZMod p) = residueP
  center_mod_q : (center : ZMod q) = residueQ
  centerP_mod_p : (centerP : ZMod p) = residueP
  centerQ_mod_q : (centerQ : ZMod q) = residueQ

/-- Off-diagonal semiprime Ramanujan packet at the CRT center. -/
def semiprimeCRTKernel
    {p q : ℕ} (C : SemiprimeCRTData p q) (n : ℤ) : ℝ :=
  semiprimeCRTProduct p q C.centerP C.centerQ n

/-- Exact D181 four-term expansion, retaining the two local
divisibility indicators. -/
theorem semiprimeCRTKernel_divisorExpansion
    {p q : ℕ} (C : SemiprimeCRTData p q) (n : ℤ) :
    semiprimeCRTKernel C n =
      1
        - (p : ℝ) * intDivIndicator p (n - C.centerP)
        - (q : ℝ) * intDivIndicator q (n - C.centerQ)
        + (p : ℝ) * (q : ℝ) *
            intDivIndicator p (n - C.centerP) *
            intDivIndicator q (n - C.centerQ) := by
  unfold semiprimeCRTKernel semiprimeCRTProduct
  rw [primeRamanujanPacket_eq_indicator,
    primeRamanujanPacket_eq_indicator]
  unfold intDivIndicator
  by_cases hp : (p : ℤ) ∣ n - C.centerP <;>
    by_cases hq : (q : ℤ) ∣ n - C.centerQ <;>
      simp [hp, hq] <;> ring

/-- The off-diagonal Gram can be written as the four finite
occupancy terms from the semiprime divisor expansion. -/
theorem semiprimeCRTGram_divisorExpansion
    {p q : ℕ} (C : SemiprimeCRTData p q)
    (S : Finset ℤ) :
    (∑ n ∈ S, semiprimeCRTKernel C n) =
      (S.card : ℝ)
        - (p : ℝ) *
            (∑ n ∈ S, intDivIndicator p (n - C.centerP))
        - (q : ℝ) *
            (∑ n ∈ S, intDivIndicator q (n - C.centerQ))
        + (p : ℝ) * (q : ℝ) *
            (∑ n ∈ S,
              intDivIndicator p (n - C.centerP) *
              intDivIndicator q (n - C.centerQ)) := by
  classical
  unfold semiprimeCRTKernel
  simp_rw [semiprimeCRTKernel_divisorExpansion]
  simp [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]


/-- The two local divisibility indicators at the distinct
adversarial centers combine into the single CRT class modulo pq. -/
theorem semiprimeIndicator_product
    {p q : ℕ} (C : SemiprimeCRTData p q) (n : ℤ) :
    intDivIndicator p (n - C.centerP) *
      intDivIndicator q (n - C.centerQ) =
      intDivIndicator (p * q) (n - C.center) := by
  unfold intDivIndicator
  by_cases hp : (p : ℤ) ∣ n - C.centerP <;>
    by_cases hq : (q : ℤ) ∣ n - C.centerQ <;>
    simp [hp, hq, C.joint_dvd_center n]

/-- D181 four-term expansion with the joint term written as
one congruence class modulo pq at the CRT center. -/
theorem semiprimeCRTKernel_divisorExpansion_single
    {p q : ℕ} (C : SemiprimeCRTData p q) (n : ℤ) :
    semiprimeCRTKernel C n =
      1
        - (p : ℝ) * intDivIndicator p (n - C.centerP)
        - (q : ℝ) * intDivIndicator q (n - C.centerQ)
        + (p : ℝ) * (q : ℝ) *
            intDivIndicator (p * q) (n - C.center) := by
  rw [semiprimeCRTKernel_divisorExpansion]
  rw [← semiprimeIndicator_product C]


/-- The normalized off-diagonal prime-pair Gram is the
semiprime CRT Ramanujan packet at the combined center. -/
theorem primePairGram_offdiag_CRT
    {p q : ℕ} (C : SemiprimeCRTData p q)
    (S : Finset ℤ) :
    (∑ n ∈ S,
      normalizedPrimeColumn p C.centerP n *
        normalizedPrimeColumn q C.centerQ n) =
      ((p : ℝ) * q)⁻¹ *
        ∑ n ∈ S, semiprimeCRTKernel C n := by
  simpa [semiprimeCRTKernel] using
    primePairGram_offdiag p q C.p_prime.pos C.q_prime.pos
      S C.centerP C.centerQ

/-- The off-diagonal Gram is exactly the four-term CRT occupancy
combination, with the joint term at the combined pq center. -/
theorem primePairGram_offdiag_occupancy
    {p q : ℕ} (C : SemiprimeCRTData p q)
    (S : Finset ℤ) :
    (∑ n ∈ S,
      normalizedPrimeColumn p C.centerP n *
        normalizedPrimeColumn q C.centerQ n) =
      ((p : ℝ) * q)⁻¹ *
        ((S.card : ℝ)
          - (p : ℝ) *
              (∑ n ∈ S, intDivIndicator p (n - C.centerP))
          - (q : ℝ) *
              (∑ n ∈ S, intDivIndicator q (n - C.centerQ))
          + (p : ℝ) * (q : ℝ) *
              (∑ n ∈ S,
                intDivIndicator (p * q) (n - C.center))) := by
  rw [primePairGram_offdiag_CRT, semiprimeCRTGram_divisorExpansion]
  have hjoint :
      (∑ n ∈ S,
        intDivIndicator p (n - C.centerP) *
          intDivIndicator q (n - C.centerQ)) =
      ∑ n ∈ S, intDivIndicator (p * q) (n - C.center) := by
    apply Finset.sum_congr rfl
    intro n hn
    exact semiprimeIndicator_product C n
  rw [hjoint]

end Erdos687Jacobs.Spine.PAP687
