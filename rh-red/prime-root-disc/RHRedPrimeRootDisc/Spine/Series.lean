import Lib.Analytic.Primes.AuxiliaryPrimes

/-!
The normalized residue-class series on the small disc. The disc input
and logarithmic derivative identity are from the compact GRH proof by
Levent Alpöge with Claude, copyright 2026 Anthropic, PBC. Apache 2.0.
Here we sum the character identities without dividing by the totient.
-/

noncomputable section
namespace RHRedPrimeRootDisc

open ArithmeticFunction DirichletCharacter Finset Filter Complex

def coeff (q n : ℕ) : ℝ :=
  if n % q = 1 then (q.totient : ℝ) * ArithmeticFunction.vonMangoldt n else 0

theorem coeff_nonneg (q n : ℕ) : 0 ≤ coeff q n := by
  unfold coeff
  split
  · exact mul_nonneg (Nat.cast_nonneg _) vonMangoldt_nonneg
  · exact le_rfl

theorem coeff_upper (q : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    (∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, coeff q n) ≤ (Real.log 4 + 4) * q * y := by
  calc
    _ ≤ ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, (q : ℝ) * Λ n := by
      refine sum_le_sum fun n _ ↦ ?_
      unfold coeff
      split
      · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le q)) vonMangoldt_nonneg
      · exact mul_nonneg (Nat.cast_nonneg _) vonMangoldt_nonneg
    _ = (q : ℝ) * Chebyshev.psi y := by rw [Chebyshev.psi, mul_sum]
    _ ≤ (q : ℝ) * ((Real.log 4 + 4) * y) :=
      mul_le_mul_of_nonneg_left (Chebyshev.psi_le_const_mul_self hy) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Only the trivial character supplies a pole. Its residue is one. -/
private def discF (q : ℕ) [NeZero q] (z : ℂ) : ℂ :=
  1 - z * ∑ χ : DirichletCharacter ℂ q, logDeriv (entireL χ) (1 + z)

private theorem coeff_eq_sum (q : ℕ) [NeZero q] (hq : 1 < q) (n : ℕ) :
    (coeff q n : ℂ) =
      ∑ χ : DirichletCharacter ℂ q, χ (n : ZMod q) * (Λ n : ℂ) := by
  rw [← sum_mul, sum_characters_eq ℂ, coeff]
  have hc : (n : ZMod q) = 1 ↔ n % q = 1 := by
    simpa only [Nat.cast_one, Nat.mod_eq_of_lt hq] using
      (ZMod.natCast_eq_natCast_iff' n 1 q)
  by_cases hn : n % q = 1
  · rw [if_pos hn, if_pos (hc.mpr hn), Complex.ofReal_mul, Complex.ofReal_natCast]
  · rw [if_neg hn, if_neg (mt hc.mp hn), Complex.ofReal_zero, zero_mul]

private theorem discF_series (q : ℕ) [NeZero q] (hq : 1 < q) (z : ℂ) (hz : 0 < z.re) :
    HasSum (fun n : ℕ ↦ (coeff q n : ℂ) / (n : ℂ) ^ (1 + z)) (discF q z / z) := by
  classical
  have hs : 1 < (1 + z).re := by
    rw [Complex.add_re, Complex.one_re]
    exact lt_add_of_pos_right _ hz
  let f (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
    χ (n : ZMod q) * (Λ n : ℂ) / (n : ℂ) ^ (1 + z)
  let a (χ : DirichletCharacter ℂ q) : ℂ :=
    (if χ = 1 then 1 else 0 : ℂ) / (1 + z - 1) - logDeriv (entireL χ) (1 + z)
  have hc (χ : DirichletCharacter ℂ q) : HasSum (f χ) (a χ) := by
    have h := LSeriesHasSum_mul_vonMangoldt χ hs
    unfold LSeriesHasSum at h
    refine h.congr_fun ?_
    intro n
    exact (LSeries.term_of_ne_zero' (Complex.ne_zero_of_one_lt_re hs)
      (fun m : ℕ ↦ χ (m : ZMod q) * (Λ m : ℂ)) n).symm
  have ha : (∑ χ, a χ) = discF q z / z := by
    unfold a discF
    rw [sum_sub_distrib, ← sum_div,
      Fintype.sum_ite_eq' (1 : DirichletCharacter ℂ q) (fun _ ↦ (1 : ℂ)),
      add_sub_cancel_left]
    field_simp [Complex.ne_zero_of_re_pos hz] <;> ring
  have hsum := hasSum_sum (s := univ) (f := f) (a := a) (fun χ _ ↦ hc χ)
  rw [ha] at hsum
  refine hsum.congr_fun ?_
  intro n
  simp only [f, coeff_eq_sum q hq n, sum_div]

/-- Nonvanishing and a bound on each z times a logarithmic derivative
follow from the same strict inequality on the closed disc. -/
private theorem discF_bound (q : ℕ) [NeZero q] (z : ℂ)
    (h : ∀ χ : DirichletCharacter ℂ q,
      ‖z‖ * ‖deriv (entireL χ) (1 + z)‖ < ‖entireL χ (1 + z)‖) :
    DifferentiableAt ℂ (discF q) z ∧ ‖discF q z‖ ≤ 2 * (q : ℝ) := by
  have hn (χ : DirichletCharacter ℂ q) : entireL χ (1 + z) ≠ 0 :=
    norm_pos_iff.mp ((mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans_lt (h χ))
  constructor
  · have hd : DifferentiableAt ℂ (fun w : ℂ ↦ 1 + w) z := by fun_prop
    have hsum : DifferentiableAt ℂ (fun w : ℂ ↦
        ∑ χ : DirichletCharacter ℂ q, logDeriv (entireL χ) (1 + w)) z := by
      refine DifferentiableAt.fun_sum (u := univ)
        (A := fun χ : DirichletCharacter ℂ q ↦ fun w : ℂ ↦ logDeriv (entireL χ) (1 + w)) ?_
      intro χ _
      have ha := analyticAt_entireL χ (1 + z)
      have hl : DifferentiableAt ℂ (logDeriv (entireL χ)) (1 + z) :=
        ha.deriv.differentiableAt.div ha.differentiableAt (hn χ)
      exact hl.comp z hd
    have h1 : DifferentiableAt ℂ (fun _ : ℂ ↦ (1 : ℂ)) z := by fun_prop
    have hi : DifferentiableAt ℂ (fun w : ℂ ↦ w) z := by fun_prop
    exact h1.sub (hi.mul hsum)
  · have hd (χ : DirichletCharacter ℂ q) : ‖z * logDeriv (entireL χ) (1 + z)‖ ≤ 1 := by
      rw [norm_mul, logDeriv_apply, norm_div, ← mul_div_assoc, div_le_one (norm_pos_iff.mpr (hn χ))]
      exact (h χ).le
    rw [discF, mul_sum]
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖∑ χ : DirichletCharacter ℂ q, z * logDeriv (entireL χ) (1 + z)‖ :=
        norm_sub_le _ _
      _ ≤ 1 + ∑ _χ : DirichletCharacter ℂ q, (1 : ℝ) :=
        add_le_add (by simp) ((norm_sum_le _ _).trans (sum_le_sum fun χ _ ↦ hd χ))
      _ = 1 + (q.totient : ℝ) := by
        rw [sum_const, card_univ, nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card,
          card_eq_totient_of_hasEnoughRootsOfUnity ℂ]
      _ ≤ _ := by
        have h₁ : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from NeZero.pos q)
        linarith only [h₁, show (q.totient : ℝ) ≤ q from Nat.cast_le.mpr (Nat.totient_le q)]

/-- One disc and one coefficient convention work for all admissible
powers of M once W passes the common cutoff. -/
theorem disc_series (M B : ℕ) [NeZero M] (hM : 4 ∣ M) :
    ∀ᶠ W : ℝ in Filter.atTop, ∀ k : ℕ, 1 < k → ((M ^ k : ℕ) : ℝ) ≤ W ^ B →
      ∃ F : ℂ → ℂ, F 0 = 1 ∧
        (∀ z : ℂ, ‖z‖ ≤ (Real.sqrt W)⁻¹ →
          DifferentiableAt ℂ F z ∧ ‖F z‖ ≤ 2 * ((M ^ k : ℕ) : ℝ)) ∧
        ∀ z : ℂ, 0 < z.re →
          HasSum (fun n : ℕ ↦ (coeff (M ^ k) n : ℂ) / (n : ℂ) ^ (1 + z)) (F z / z) := by
  have hm : 1 < M := lt_of_lt_of_le (by decide : 1 < 4) (Nat.le_of_dvd (NeZero.pos M) hM)
  filter_upwards [Real.tendsto_sqrt_atTop (tendsto_inv_atTop_nhdsGT_zero
    (eventually_mul_norm_deriv_entireL_lt (2 * B : ℕ) hM)), eventually_ge_atTop (0 : ℝ)]
    with W h hW k hk hq
  have hq1 : 1 < M ^ k := one_lt_pow₀ hm (by omega)
  have hr : (((Real.sqrt W)⁻¹) ^ (2 * B))⁻¹ = W ^ B := by
    rw [inv_pow, inv_inv, pow_mul, Real.sq_sqrt hW]
  refine ⟨discF (M ^ k), by simp [discF], ?_, discF_series _ hq1⟩
  intro z hz
  apply discF_bound
  intro χ
  have hb := h k hk χ (1 + z) (by simpa only [Nat.cast_pow, Real.rpow_natCast, hr] using hq)
    (by simpa [dist_eq_norm] using hz)
  exact (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans_lt (lt_of_not_ge hb)

end RHRedPrimeRootDisc
