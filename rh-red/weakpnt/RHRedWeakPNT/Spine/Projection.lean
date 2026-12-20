import RHRedWeakPNT.Spine.Defs

/-!
The kernel calculation in `real_factors` is adapted from
Lib/Analytic/Primes/AuxiliaryPrimes.lean in the compact edition of
Levent Alpöge's GRH proof, copyright 2026 Anthropic, PBC, Apache License 2.0.
Here the algebraic step is separated from the analytic estimates.

The character sum over level M² gives exactly the part of the level M^k
sum coming from the image of changeLevel. Only the complement is estimated.
-/

noncomputable section
namespace RHRedWeakPNT

open ArithmeticFunction DirichletCharacter Finset

section Kernel
open Polynomial ZMod MulChar

/-- Order dividing two forces descent to the fixed level. The quadratic
equation for c makes the unit in the kernel a square (1 + 2c)². -/
theorem real_factors (M : ℕ) [NeZero M] (hM : 4 ∣ M) (k : ℕ) (hk : 2 ≤ k)
    (χ : DirichletCharacter ℂ (M ^ k)) (h : χ ^ 2 = 1) :
    χ.FactorsThrough (M ^ 2) := by
  obtain ⟨m, f⟩ := hM
  refine (χ.factorsThrough_iff_ker_unitsMap (pow_dvd_pow M hk)).2 fun u hu ↦ ?_
  refine ((intCast_eq_intCast_iff_dvd_sub u.1.cast 1 _).1
    (by simp; use congr($hu.1))).elim fun t a ↦ ?_
  obtain ⟨⟨c⟩⟩ := (C (M * m * t) + X ^ 2 + X).existsUnique_nilpotent_sub_and_aeval_eq_zero
    (x := 0 * u.1) ⟨k, by simp [mul_pow, natCast_pow_eq_zero_of_le]⟩ (by simp), congr($a + u.1)
  ext
  simpa [show u = (1 + 2 * c) ^ 2 by simp [f, map_ofNat] at *; grind, ← pow_apply', h]
    using one_apply_coe u

end Kernel

private def piece {q : ℕ} (a : ℕ) (x : ℝ) (χ : DirichletCharacter ℂ q) : ℂ :=
  χ ((a : ZMod q)⁻¹) * twist χ x

/-- Orthogonality with the inclusive floor convention of truncated Perron. -/
private theorem sum_piece (q : ℕ) [NeZero q] (a : ℕ) (ha : a.Coprime q) (x : ℝ) :
    ∑ χ : DirichletCharacter ℂ q, piece a x χ =
      (((q.totient : ℝ) * psiAP q (a % q) x : ℝ) : ℂ) := by
  classical
  rw [Complex.ofReal_mul, Complex.ofReal_natCast, psiAP, Complex.ofReal_sum]
  simp only [piece, twist, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n _ ↦ ?_
  calc
    _ = (∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q)⁻¹) * χ (n : ZMod q)) * (Λ n : ℂ) := by
      rw [sum_mul]
      exact sum_congr rfl fun χ _ ↦ by ring
    _ = _ := by
      rw [sum_char_inv_mul_char_eq ℂ ((ZMod.isUnit_iff_coprime a q).mpr ha)]
      have hc := ZMod.natCast_eq_natCast_iff' a n q
      by_cases hn : n % q = a % q
      · rw [if_pos (hc.mpr hn.symm), if_pos hn]
      · rw [if_neg (mt hc.mp (Ne.symm hn)), if_neg hn, Complex.ofReal_zero, zero_mul, mul_zero]

/-- At these levels even the values at nonunits agree, since the prime
supports of M² and M^k coincide. -/
private theorem lift_nat (M k : ℕ) (hk : 2 ≤ k) (χ : DirichletCharacter ℂ (M ^ 2)) (n : ℕ) :
    changeLevel (pow_dvd_pow M hk) χ (n : ZMod (M ^ k)) = χ (n : ZMod (M ^ 2)) := by
  by_cases hn : n.Coprime M
  · have hu : n.Coprime (M ^ k) := (Nat.coprime_pow_right_iff (by omega : 0 < k) n M).2 hn
    have hh := changeLevel_eq_cast_of_dvd χ (pow_dvd_pow M hk) (ZMod.unitOfCoprime n hu)
    rw [ZMod.coe_unitOfCoprime, ZMod.cast_natCast (pow_dvd_pow M hk)] at hh
    exact hh
  · have hu (j : ℕ) (hj : 0 < j) : ¬IsUnit (n : ZMod (M ^ j)) := by
      rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff hj]
      exact hn
    rw [MulChar.map_nonunit _ (hu k (by omega)), MulChar.map_nonunit _ (hu 2 (by decide))]

private theorem inv_weight {q : ℕ} (χ : DirichletCharacter ℂ q) {a : ℕ} (ha : a.Coprime q) :
    χ ((a : ZMod q)⁻¹) = (χ (a : ZMod q))⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul, ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime a q).mpr ha), map_one]

private theorem lift_piece (M k : ℕ) (hk : 2 ≤ k) (a : ℕ) (ha : a.Coprime M) (x : ℝ)
    (χ : DirichletCharacter ℂ (M ^ 2)) :
    piece a x (changeLevel (pow_dvd_pow M hk) χ) = piece a x χ := by
  have hc (j : ℕ) (hj : 0 < j) : a.Coprime (M ^ j) := (Nat.coprime_pow_right_iff hj _ _).2 ha
  unfold piece
  rw [inv_weight _ (hc k (by omega)), inv_weight _ (hc 2 (by decide)), lift_nat M k hk]
  simp only [twist, lift_nat M k hk]

/-- Compare two levels at the same x. The loss is at most q times the
uniform error per character whose square is nonprincipal. -/
theorem comparison (M : ℕ) [NeZero M] (hM : 4 ∣ M) (k : ℕ) (hk : 2 ≤ k)
    (x : ℝ) (a : ℕ) (ha : a.Coprime M) (haq : a < M ^ k) (E : ℝ) (hE : 0 ≤ E)
    (hχ : ∀ χ : DirichletCharacter ℂ (M ^ k), χ ^ 2 ≠ 1 → ‖twist χ x‖ ≤ E) :
    |((M ^ k).totient : ℝ) * psiAP (M ^ k) a x -
      ((M ^ 2).totient : ℝ) * psiAP (M ^ 2) (a % (M ^ 2)) x| ≤ ((M ^ k : ℕ) : ℝ) * E := by
  classical
  let S : Finset (DirichletCharacter ℂ (M ^ k)) :=
    univ.image (changeLevel (R := ℂ) (pow_dvd_pow M hk))
  have hs : ∑ χ ∈ S, piece a x χ = ∑ χ : DirichletCharacter ℂ (M ^ 2), piece a x χ := by
    unfold S
    rw [sum_image (changeLevel_injective (R := ℂ) (pow_dvd_pow M hk)).injOn]
    exact sum_congr rfl fun χ _ ↦ lift_piece M k hk a ha x χ
  have hc (j : ℕ) (hj : 0 < j) : a.Coprime (M ^ j) := (Nat.coprime_pow_right_iff hj _ _).2 ha
  have hdiff : ∑ χ ∈ univ \ S, piece a x χ =
      ((((M ^ k).totient : ℝ) * psiAP (M ^ k) a x -
         ((M ^ 2).totient : ℝ) * psiAP (M ^ 2) (a % (M ^ 2)) x : ℝ) : ℂ) := by
    rw [sum_sdiff_eq_sub (subset_univ S), hs, sum_piece _ a (hc k (by omega)),
        sum_piece _ a (hc 2 (by decide)), Nat.mod_eq_of_lt haq, Complex.ofReal_sub]
  have hcard : ((univ \ S).card : ℝ) ≤ ((M ^ k : ℕ) : ℝ) := by
    apply Nat.cast_le.mpr
    refine le_trans (Finset.card_le_univ _) ?_
    rw [← Nat.card_eq_fintype_card, card_eq_totient_of_hasEnoughRootsOfUnity]
    exact Nat.totient_le _
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hdiff]
  calc
    _ ≤ ∑ χ ∈ univ \ S, ‖piece a x χ‖ := norm_sum_le _ _
    _ ≤ ∑ _χ ∈ univ \ S, E := by
      refine sum_le_sum fun χ hmem ↦ ?_
      have hn : χ ^ 2 ≠ 1 := by
        intro he
        obtain ⟨_, χ₀, heq⟩ := real_factors M hM k hk χ he
        exact (mem_sdiff.mp hmem).2 (mem_image.mpr ⟨χ₀, mem_univ _, heq.symm⟩)
      rw [piece, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (hχ χ hn)
    _ = ((univ \ S).card : ℝ) * E := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hE

end RHRedWeakPNT
