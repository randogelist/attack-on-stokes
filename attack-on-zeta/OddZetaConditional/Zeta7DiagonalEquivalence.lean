import OddZetaConditional.FactorialSeparation
import OddZetaConditional.Zeta7DiagonalEuler
import OddZetaConditional.Zeta7EulerEnclosure

/-!
# Fixed-depth Euler equivalence for the actual zeta(7)

The universal factorial-separation theorem supplies arbitrarily large
indices with separation greater than 1/(k+2), conditional on irrationality.
At those indices J=k*k already makes the complete Euler enclosure fit
inside the exact checker's cell. This closes the converse of the diagonal
receiver; it does not supply an inhabitant of the cofinal certificate.

PREPARED_SOURCE. No native elaboration, kernel audit, or certification is
claimed. The classical enclosure is supplied by its prepared proof module.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.Zeta7DiagonalEquivalence

open Zeta7EulerCertificate Zeta7EulerEnclosure Zeta7DiagonalEuler

/-- A short interval containing a separated point lies inside the same
integer cell as its lower endpoint. This is purely real arithmetic. -/
private theorem interval_cell_of_separation
    (l u y b epsilon width margin : ℝ)
    (hbl : b ≤ l) (hlb : l < b + 1)
    (hly : l ≤ y) (hyu : y ≤ u) (hwidth : u - l = width)
    (hepsilon : 0 < epsilon) (hgap : width + epsilon < margin)
    (hsep0 : margin < |y - b|) (hsep1 : margin < |y - (b + 1)|) :
    b + epsilon ≤ l ∧ u ≤ b + 1 - epsilon := by
  have hyb : 0 ≤ y - b := by linarith
  rw [abs_of_nonneg hyb] at hsep0
  have hyb1 : y < b + 1 := by
    by_contra hn
    have hnonneg : 0 ≤ y - (b + 1) := by linarith
    rw [abs_of_nonneg hnonneg] at hsep1
    linarith
  rw [abs_of_nonpos (by linarith : y - (b + 1) ≤ 0)] at hsep1
  constructor <;> linarith

/-- Completeness of the finite checker when the true value is separated
by more than the entire scaled enclosure width plus its safety margin. -/
theorem eulerCheck_of_strict_separation (x : ℝ) (k J : ℕ)
    (hxL : (eulerNum J : ℝ) / (eulerDen J : ℝ) ≤ x)
    (hxU : x ≤ ((eulerNum J : ℝ) + (eulerWidth J : ℝ)) /
      (eulerDen J : ℝ))
    (hgap : (k.factorial : ℝ) * (eulerWidth J : ℝ) / (eulerDen J : ℝ) +
      1 / (eulerScale k : ℝ) < 1 / ((k : ℝ) + 2))
    (hsep : ∀ z : ℤ, 1 / ((k : ℝ) + 2) <
      |(k.factorial : ℝ) * x - (z : ℝ)|) :
    eulerCheck k J = true := by
  let D : ℝ := eulerDen J
  let B : ℝ := eulerScale k
  let F : ℝ := k.factorial
  let A : ℝ := eulerNum J
  let W : ℝ := eulerWidth J
  let b : ℤ := eulerCell k J
  have hD : 0 < D := by
    dsimp [D]
    exact_mod_cast eulerDen_pos J
  have hB : 0 < B := by
    dsimp [B]
    exact_mod_cast eulerScale_pos k
  have hF : 0 < F := by
    dsimp [F]
    exact_mod_cast Nat.factorial_pos k
  have hDI : 0 < (eulerDen J : ℤ) := by
    exact_mod_cast eulerDen_pos J
  have hsplit := Int.ediv_mul_add_emod
    ((k.factorial : ℤ) * eulerNum J) (eulerDen J : ℤ)
  have hrem0 := Int.emod_nonneg
    ((k.factorial : ℤ) * eulerNum J) hDI.ne'
  have hrem1 := Int.emod_lt_of_pos
    ((k.factorial : ℤ) * eulerNum J) hDI
  change b * (eulerDen J : ℤ) +
    ((k.factorial : ℤ) * eulerNum J) % (eulerDen J : ℤ) =
      (k.factorial : ℤ) * eulerNum J at hsplit
  have hbLInt : b * (eulerDen J : ℤ) ≤
      (k.factorial : ℤ) * eulerNum J := by
    nlinarith only [hsplit, hrem0]
  have hbUInt : (k.factorial : ℤ) * eulerNum J <
      (b + 1) * (eulerDen J : ℤ) := by
    nlinarith only [hsplit, hrem1]
  have hbL : (b : ℝ) * D ≤ F * A := by
    dsimp [D, F, A]
    exact_mod_cast hbLInt
  have hbU : F * A < ((b : ℝ) + 1) * D := by
    dsimp [D, F, A]
    exact_mod_cast hbUInt
  have hbl : (b : ℝ) ≤ F * A / D := (le_div_iff₀ hD).2 hbL
  have hlb : F * A / D < (b : ℝ) + 1 := (div_lt_iff₀ hD).2 hbU
  change A / D ≤ x at hxL
  change x ≤ (A + W) / D at hxU
  have hly := mul_le_mul_of_nonneg_left hxL hF.le
  have hyu := mul_le_mul_of_nonneg_left hxU hF.le
  rw [← mul_div_assoc] at hly hyu
  change F * W / D + 1 / B < 1 / ((k : ℝ) + 2) at hgap
  have hsep0 : 1 / ((k : ℝ) + 2) < |F * x - (b : ℝ)| := hsep b
  have hsep1 : 1 / ((k : ℝ) + 2) < |F * x - ((b : ℝ) + 1)| := by
    simpa only [Int.cast_add, Int.cast_one] using hsep (b + 1)
  have hcell := interval_cell_of_separation
    (F * A / D) (F * (A + W) / D) (F * x) (b : ℝ)
    (1 / B) (F * W / D) (1 / ((k : ℝ) + 2))
    hbl hlb hly hyu (by ring) (one_div_pos.mpr hB) hgap hsep0 hsep1
  have hlow : ((b : ℝ) * B + 1) / B ≤ F * A / D := by
    calc
      _ = (b : ℝ) + 1 / B := by field_simp [hB.ne'] <;> ring
      _ ≤ _ := hcell.1
  have hupp : F * (A + W) / D ≤ (((b : ℝ) + 1) * B - 1) / B := by
    calc
      _ ≤ (b : ℝ) + 1 - 1 / B := hcell.2
      _ = _ := by field_simp [hB.ne'] <;> ring
  have hlowCross := (div_le_div_iff₀ hB hD).mp hlow
  have huppCross := (div_le_div_iff₀ hD hB).mp hupp
  have hL : (b : ℝ) * D * B + D ≤ F * A * B := by
    nlinarith only [hlowCross]
  have hU : F * (A + W) * B + D ≤ ((b : ℝ) + 1) * D * B := by
    nlinarith only [huppCross]
  change eulerCellCheck k J (eulerCell k J) = true
  apply (eulerCellCheck_iff k J (eulerCell k J)).2
  constructor
  · dsimp [b, D, B, F, A] at hL
    exact_mod_cast hL
  · dsimp [b, D, B, F, A, W] at hU
    exact_mod_cast hU

/-- The diagonal enclosure width plus the checker margin is smaller
than the universal factorial separation threshold from k=2 onward. -/
theorem diagonal_width_add_margin (k : ℕ) (hk : 2 ≤ k) :
    (k.factorial : ℝ) * (64 / 63 : ℝ) / (2 : ℝ) ^ (k * k) +
      1 / (2 : ℝ) ^ (k * k) < 1 / ((k : ℝ) + 2) := by
  have hN := diagonalWidthNumerator_bound k hk
  have hR : ((k : ℝ) + 2) * (64 * (k.factorial : ℝ) + 63) <
      63 * (2 : ℝ) ^ (k * k) := by
    exact_mod_cast hN
  have hpow : 0 < (2 : ℝ) ^ (k * k) := by positivity
  have hkpos : 0 < (k : ℝ) + 2 := by positivity
  calc
    _ = (64 * (k.factorial : ℝ) + 63) /
        (63 * (2 : ℝ) ^ (k * k)) := by
      field_simp <;> ring
    _ < 1 / ((k : ℝ) + 2) :=
      (div_lt_div_iff₀ (mul_pos (by norm_num) hpow) hkpos).2
        (by nlinarith only [hR])

theorem diagonalCheck_of_factorialSeparation (k : ℕ) (hk : 2 ≤ k)
    (hsep : ∀ z : ℤ, 1 / ((k : ℝ) + 2) <
      |(k.factorial : ℝ) * oddZeta 3 - (z : ℝ)|) :
    eulerCheck k (k * k) = true := by
  apply eulerCheck_of_strict_separation (oddZeta 3) k (k * k)
    (ZETA7_EULER_ENCLOSURE (k * k)).1
    (ZETA7_EULER_ENCLOSURE (k * k)).2
  · rw [mul_div_assoc, eulerWidth_readout]
    simpa only [eulerScale, Nat.cast_pow, Nat.cast_ofNat, mul_div_assoc]
      using diagonal_width_add_margin k hk
  · exact hsep

theorem diagonalCertificate_of_irrational (h : Irrational (oddZeta 3)) :
    DiagonalEulerCertificate := by
  have hsep :=
    (FactorialSeparation.irrational_iff_cofinalFactorialSeparation (oddZeta 3)).mp h
  intro N
  obtain ⟨k, hk, hdist⟩ := hsep (max N 2)
  exact ⟨k, hk, diagonalCheck_of_factorialSeparation k
    (le_trans (le_max_right N 2) hk) hdist⟩

/-- Full mathematical equivalence for the actual zeta value. This does
not provide either side as a theorem without its stated argument. -/
theorem ZETA7_DIAGONAL_EULER_IFF :
    DiagonalEulerCertificate ↔ Irrational (oddZeta 3) := by
  constructor
  · exact ZETA7_IRRATIONAL_OF_DIAGONAL_EULER_CERTIFICATE ZETA7_EULER_ENCLOSURE
  · exact diagonalCertificate_of_irrational

/-- Fixing J=k*k preserves cofinal success, without asserting that each
individual passing pair (k,J) also passes at the diagonal truncation. -/
theorem ZETA7_COFINAL_EULER_IFF_DIAGONAL :
    CofinalEulerCertificate ↔ DiagonalEulerCertificate := by
  constructor
  · intro h
    exact diagonalCertificate_of_irrational
      (ZETA7_IRRATIONAL_OF_COFINAL_EULER_CERTIFICATE ZETA7_EULER_ENCLOSURE h)
  · exact cofinalEulerCertificate_of_diagonal

/-- The one-index integer residue condition is equivalent to irrationality;
its cofinal arithmetic assertion remains the open research obligation. -/
theorem ZETA7_DIAGONAL_RESIDUE_IFF :
    (∀ N : ℕ, ∃ k : ℕ, max N 2 ≤ k ∧
      63 * (eulerQ (k * k) : ℤ) ≤ diagonalResidue k ∧
      diagonalResidue k ≤
        (63 * (eulerScale k : ℤ) - 64 * (k.factorial : ℤ) - 63) *
          (eulerQ (k * k) : ℤ)) ↔ Irrational (oddZeta 3) :=
  diagonalCertificate_iff_residues.symm.trans ZETA7_DIAGONAL_EULER_IFF

end AttackOnZeta.Zeta7DiagonalEquivalence
