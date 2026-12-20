import QQRH_PartB.Spine.Factor

/-! The arithmetic step of §09, conditional on the eventual estimates. -/

set_option autoImplicit false

namespace QQRHPrimeRootArithmetic.PartA
open PrimeSeedAdmissibility

/-- A common leading coefficient with a quadratic loss on the lower side. -/
def QuarticBounds (K : ℕ → ℕ) (B : ℝ) : Prop :=
  ∃ (C : ℝ) (N : ℕ), ∀ m : ℕ, N ≤ m →
    (K m : ℝ) ≤ B * (m : ℝ) ^ 4 ∧
    B * (m : ℝ) ^ 4 ≤ (K m : ℝ) + C * (m : ℝ) ^ 2

private theorem fourth_gap {p q : ℝ} (hp : 0 ≤ p) (h : 2 * p + 1 ≤ q) :
    16 * p ^ 4 + q ^ 3 ≤ q ^ 4 := by
  have hq : 0 ≤ q := by linarith
  have hcube : (2 * p) ^ 3 ≤ q ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hprod := mul_le_mul hcube (show 2 * p ≤ q - 1 by linarith)
    (by positivity : 0 ≤ 2 * p) (by positivity : 0 ≤ q ^ 3)
  linarith only [hprod]

/-- At a sufficiently late good edge, B q³ ≤ C q² contradicts q > C/B. -/
theorem quartic_zero_of_factor16 {K : ℕ → ℕ} {B : ℝ}
    (hfactor : PrimeRootFactor16 K) (hB0 : 0 ≤ B)
    (hbounds : QuarticBounds K B) : B = 0 := by
  obtain ⟨C, N, hK⟩ := hbounds
  by_contra hne
  have hB : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hne)
  obtain ⟨k, hk⟩ := exists_nat_gt (C / B)
  obtain ⟨n, hn, _, hgood⟩ := hfactor (max N k)
  let p := primeChain 5 n
  let q := primeChain 5 (n + 1)
  have hp : max N k ≤ p := hn.trans (PartB.chain_lower n)
  have hq : max N k ≤ q := (hn.trans (Nat.le_succ n)).trans (PartB.chain_lower (n + 1))
  have hstep : 2 * p + 1 ≤ q :=
    (primeChain_admissible (p := 5) (by decide) (by decide) n).lower_bound
  have hstep' : (2 : ℝ) * p + 1 ≤ (q : ℝ) := by exact_mod_cast hstep
  have hp0 : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
  have hq0 : 0 < (q : ℝ) := by linarith only [hp0, hstep']
  have hkq : (k : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast (show k ≤ q from (le_max_right N k).trans hq)
  have hlarge : C < (q : ℝ) * B := (div_lt_iff₀ hB).mp (hk.trans_le hkq)
  have hloss := mul_lt_mul_of_pos_right hlarge (pow_pos hq0 2)
  have hgap := mul_le_mul_of_nonneg_left (fourth_gap hp0 hstep') hB0
  have hu := (hK p ((le_max_left N k).trans hp)).1
  have hl := (hK q ((le_max_left N k).trans hq)).2
  change K q ≤ 16 * K p at hgood
  have hgood' : (K q : ℝ) ≤ 16 * (K p : ℝ) := by exact_mod_cast hgood
  linarith only [hgap, hloss, hu, hl, hgood']

end QQRHPrimeRootArithmetic.PartA
