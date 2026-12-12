import KTheta6N.Spine.KThetaNormalizerMiddle
import KTheta6N.Spine.KThetaNormalizerProfile

/-!
An explicit middle-cutoff bridge. This is a candidate source, not a compiler
receipt. It deliberately exposes the still-unproved entry, scale valuation,
and finite allocation inequalities. It makes no all-prime or asymptotic claim.
-/

open Polynomial Finset
open scoped BigOperators

noncomputable section
namespace KTheta.CustomMiddle

/-- The frozen numerical threshold supplies both hypotheses used by the
generic full-denominator moment theorem on the entire middle-prime band. -/
theorem middle_size_conditions (n p : ℕ)
    (hn : Normalization.Profile.localThreshold ≤ n) (hsmall : n < 108*p) :
    5 ≤ p ∧ 40*n+10 < p^2 := by
  have hnNat : 466561 ≤ n := by simpa [Normalization.Profile.localThreshold] using hn
  have hp5 : 5 ≤ p := by omega
  have hnInt : (466561 : ℤ) ≤ n := by exact_mod_cast hnNat
  have hpInt : (n : ℤ) < 108*(p : ℤ) := by exact_mod_cast hsmall
  have hn0 : (0 : ℤ) ≤ n := by exact_mod_cast (Nat.zero_le n)
  have hprod : (0 : ℤ) ≤ (n : ℤ) * ((n : ℤ)-466561) :=
    mul_nonneg hn0 (by linarith)
  have hsq : (0 : ℤ) ≤ (108*(p : ℤ)-(n : ℤ)) * (108*(p : ℤ)+(n : ℤ)) :=
    mul_nonneg (by linarith) (by linarith)
  have hfinal : 40*(n : ℤ)+10 < (p : ℤ)^2 := by nlinarith [hprod, hsq]
  exact ⟨hp5, by exact_mod_cast hfinal⟩

/-- An arbitrary finite selection dominates its common cutoff minus its
positive deficits. This is the arithmetic step used for the first `6*n`
sorted slots; it does not require the slots to be sorted. -/
theorem finite_cutoff_bound {ι : Type*} [Fintype ι] (v : ℚ) (t : ι → ℚ) :
    (Fintype.card ι : ℚ) * v - ∑ i, max 0 (v - t i) ≤ ∑ i, t i := by
  classical
  calc
    (Fintype.card ι : ℚ) * v - ∑ i, max 0 (v - t i) =
        ∑ i, (v - max 0 (v - t i)) := by
          simp [Finset.sum_sub_distrib, nsmul_eq_mul]
    _ ≤ ∑ i, t i := by
      apply Finset.sum_le_sum
      intro i hi
      have h := le_max_right (0 : ℚ) (v - t i)
      linarith

/-- Once the correct finite class allocation and exact scale valuation have
been provided, the already-audited full-entry determinant theorem gives the
actual frozen middle exponent. The three hypotheses `hentry`, `hscale`, and
`hdeficit` are mathematical proof obligations, not assertions proved here. -/
theorem F_GV_of_middle_cutoff_witness (n p : ℕ) [Fact p.Prime]
    (E : Fin (6*n) → ℚ[X])
    (hE : ∀ a, (E a).natDegree < 6*n)
    (hU : (NormMiddle.coeffMatrix E).det = 1)
    (t : Fin (6*n) → ℚ)
    (hentry : ∀ a b, Apery.GV p
      (Apery.μX (8*n) (Family.D n ^ 5 * E a * E b)) ((t a + t b)/2 - 4))
    (hscale : (Normalization.Profile.sigma n p : ℚ) =
      (padicValRat p (Family.scale n) : ℚ))
    (hdeficit : ∑ a, max 0 ((Normalization.Profile.middleLevel n p : ℚ) - t a) ≤
      ((∑ c ∈ Finset.range (p/2+1),
        Normalization.Profile.middleDeficit n p c : ℤ) : ℚ)) :
    Apery.GV p (Family.F n) (Normalization.Profile.Lmiddle n p : ℚ) := by
  have hdet := NormMiddle.F_GV_of_full_entries n p E hE hU t hentry
  have hcut := finite_cutoff_bound (Normalization.Profile.middleLevel n p : ℚ) t
  simp only [Fintype.card_fin] at hcut
  have hmain : (Normalization.Profile.Lmiddle n p : ℚ) ≤
      (padicValRat p (Family.scale n) : ℚ) + (∑ a, t a) - 24*n := by
    unfold Normalization.Profile.Lmiddle
    push_cast
    rw [hscale]
    -- The profile uses Int.ofNat, while the cutoff inequality uses a
    -- natural-number cast. Record their equality explicitly.
    have hcard : ((Int.ofNat (6*n) : ℤ) : ℚ) = 6 * (n : ℚ) := by
      simp only [Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_ofNat,
        Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]
    try simp only [hcard]
    push_cast at hcut hdeficit
    linarith
  exact hdet.mono hmain

/-- The rational Gauss-valuation form gives the integer coefficient bound
required by the normalizer, including zero coefficients. -/
theorem coeff_of_middle_cutoff_witness (n p : ℕ)
    (h : Apery.GV p (Family.F n) (Normalization.Profile.Lmiddle n p : ℚ))
    (i : ℕ) : (Family.F n).coeff i = 0 ∨
      Normalization.Profile.Lmiddle n p ≤ padicValRat p ((Family.F n).coeff i) := by
  rcases h i with hz | hb
  · exact Or.inl hz
  · right
    exact_mod_cast hb

/-- Exact schedule dispatch; endpoint cuts are the same as in Profile.L. -/
theorem profile_eq_middle (n p : ℕ)
    (hn : Normalization.Profile.localThreshold ≤ n)
    (hsmall : n < 108*p) (hmid : p ≤ 3*n) :
    Normalization.Profile.L n p = Normalization.Profile.Lmiddle n p := by
  have hnot : ¬ n < Normalization.Profile.localThreshold := by omega
  have hnotSmall : ¬ 108*p ≤ n := by omega
  simp only [Normalization.Profile.L, hnot, hnotSmall, hmid, if_false, if_true]

/-- An exact coefficient bound can be read as a bound for the frozen schedule
in the middle band. The existence of such a bound remains a separate input. -/
theorem coeff_for_frozen_profile (n p : ℕ)
    (hn : Normalization.Profile.localThreshold ≤ n)
    (hsmall : n < 108*p) (hmid : p ≤ 3*n)
    (h : Apery.GV p (Family.F n) (Normalization.Profile.Lmiddle n p : ℚ))
    (i : ℕ) : (Family.F n).coeff i = 0 ∨
      Normalization.Profile.L n p ≤ padicValRat p ((Family.F n).coeff i) := by
  rw [profile_eq_middle n p hn hsmall hmid]
  exact coeff_of_middle_cutoff_witness n p h i

end KTheta.CustomMiddle
