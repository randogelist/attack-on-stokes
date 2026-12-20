import FRONTIER_PRIME.UniformChebotarev.LocalField

/-! Compare the contribution of the prime ideals over q with that of a
completely split rational prime. Above the square root of the height, only
the first power of a prime of residue degree one can contribute. -/

namespace FrontierPrime.UC
set_option autoImplicit false

theorem mass_gap {m n q v : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hq : q.Prime)
    (hqv : q ≤ v) :
    |localMass m n v q - splitPrimeMass m n q| ≤
      (ES.degreeK m n : ℝ) * Real.log (v : ℝ) := by
  have hg := (local_facts hm hn hq).2.1
  have hq0 : 0 < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hq1 : 1 ≤ q := hq.pos
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq1)
  have hlogv : Real.log (q : ℝ) ≤ Real.log (v : ℝ) :=
    Real.log_le_log hq0 (Nat.cast_le.mpr hqv)
  have hp : (q : ℝ) ^ Nat.log q v ≤ (v : ℝ) := by
    rw [← Nat.cast_pow]
    exact Nat.cast_le.mpr (Nat.pow_log_le_self q (hq.pos.trans_le hqv).ne')
  have hlog := Real.log_le_log (pow_pos hq0 _) hp
  rw [Real.log_pow] at hlog
  have hdiv : inertiaDegree m n q * (Nat.log q v / inertiaDegree m n q) ≤ Nat.log q v := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have hl : 0 ≤ localMass m n v q := by
    unfold localMass
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hlogq
  have hu : localMass m n v q ≤ (ES.degreeK m n : ℝ) * Real.log (v : ℝ) := by
    unfold localMass
    rw [mul_assoc]
    exact mul_le_mul (Nat.cast_le.mpr hg)
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdiv) hlogq).trans hlog)
      (mul_nonneg (Nat.cast_nonneg _) hlogq) (Nat.cast_nonneg _)
  have hs : 0 ≤ splitPrimeMass m n q ∧
      splitPrimeMass m n q ≤ (ES.degreeK m n : ℝ) * Real.log (v : ℝ) := by
    unfold splitPrimeMass
    split
    · exact ⟨mul_nonneg (Nat.cast_nonneg _) hlogq,
        mul_le_mul_of_nonneg_left hlogv (Nat.cast_nonneg _)⟩
    · exact ⟨le_rfl, hl.trans hu⟩
  exact abs_le.mpr ⟨by linarith only [hl, hs.2], by linarith only [hu, hs.1]⟩

theorem mass_exact {m n q v : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hq : q.Prime)
    (hqv : q ≤ v) (hl : max (max m n) (Nat.sqrt v) < q) :
    localMass m n v q = splitPrimeMass m n q := by
  obtain ⟨hmn, hsqrt⟩ := max_lt_iff.mp hl
  obtain ⟨hmq, hnq⟩ := max_lt_iff.mp hmn
  have hlog : Nat.log q v = 1 := Nat.log_eq_one_iff'.mpr ⟨hqv, Nat.sqrt_lt.mp hsqrt⟩
  obtain ⟨hf, _, hsf, hfs⟩ := local_facts hm hn hq
  by_cases hs : ES.fullySplit m n q
  · have hg : primesAbove m n q = ES.degreeK m n := hs.2
    simp [localMass, splitPrimeMass, hs, hg, hsf hs, hlog]
  · have hne : inertiaDegree m n q ≠ 1 := fun he => hs (hfs hmq hnq he)
    have hlt : 1 < inertiaDegree m n q := by omega
    simp [localMass, splitPrimeMass, hs, hlog, Nat.div_eq_of_lt hlt]

end FrontierPrime.UC
