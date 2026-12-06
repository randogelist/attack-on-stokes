import OddZetaConditional.Zeta3ReciprocalCubes
import OddZetaConditional.FactorialSeparation
import Mathlib.Tactic

/-!
# Exact one-sided certificates for the zeta(3) determinant roots

The arithmetic check below is a literal integer computation. Its finite
soundness proof uses only a strict lower approximation and a specified
rational upper error bound. No prime sum, GRH, HVR, Jensen estimate,
irrationality measure, or previously proved irrationality is imported.

The actual determinant enclosure has a paper derivation in
`calibration/ZETA3_INDEPENDENT_DETERMINANT_B_TIER.md`; its Lean proof is
still an explicit input. Cofinal success of the check is a separate OPEN
arithmetic obligation. Neither input is declared as an axiom here.

PREPARED_SOURCE: static review only; no native elaboration, kernel audit,
or certification is claimed.
-/

set_option autoImplicit false

namespace AttackOnZeta.Zeta3DeterminantCertificate

/-- Error denominator for the established paper bound at order n >= 1. -/
def errorDen (n : ℕ) : ℕ := n ^ 2 * (n + 1) ^ 2

/-- The remainder of F*U/V must leave room for the complete upper error
F/T before the next integer. All subexpressions are integer arithmetic. -/
def RawConditions (F T : ℕ) (U : ℤ) (V : ℕ) : Prop :=
  0 < F ∧ 0 < T ∧ 0 < V ∧
    (T : ℤ) * (((F : ℤ) * U) % (V : ℤ)) + (F : ℤ) * (V : ℤ) <
      (T : ℤ) * (V : ℤ)

instance (F T : ℕ) (U : ℤ) (V : ℕ) : Decidable (RawConditions F T U V) := by
  unfold RawConditions
  infer_instance

def rawCheck (F T : ℕ) (U : ℤ) (V : ℕ) : Bool :=
  decide (RawConditions F T U V)

theorem rawCheck_iff (F T : ℕ) (U : ℤ) (V : ℕ) :
    rawCheck F T U V = true ↔ RawConditions F T U V := by
  simp [rawCheck]

/-- An exact finite example. This is not a cofinality assertion. -/
theorem rawCheck_six_rootTwo : rawCheck 6 36 4887 4105 = true := by
  decide

noncomputable section

/-- Generic finite soundness: every x in (U/V,U/V+1/T] has F*x
strictly between two consecutive integers when the check passes. -/
theorem rawCheck_sound (x : ℝ) (F T : ℕ) (U : ℤ) (V : ℕ)
    (hl : (U : ℝ) / (V : ℝ) < x)
    (hu : x ≤ (U : ℝ) / (V : ℝ) + 1 / (T : ℝ))
    (H : rawCheck F T U V = true) :
    ∀ z : ℤ, (F : ℝ) * x ≠ (z : ℝ) := by
  obtain ⟨hFN, hTN, hVN, hsmall⟩ := (rawCheck_iff F T U V).mp H
  have hF : 0 < (F : ℝ) := by exact_mod_cast hFN
  have hT : 0 < (T : ℝ) := by exact_mod_cast hTN
  have hV : 0 < (V : ℝ) := by exact_mod_cast hVN
  have hVI : 0 < (V : ℤ) := by exact_mod_cast hVN
  let b : ℤ := ((F : ℤ) * U) / (V : ℤ)
  let R : ℤ := ((F : ℤ) * U) % (V : ℤ)
  have hsplit : b * (V : ℤ) + R = (F : ℤ) * U :=
    Int.ediv_mul_add_emod ((F : ℤ) * U) (V : ℤ)
  have hR0I : 0 ≤ R := Int.emod_nonneg _ hVI.ne'
  have hR0 : 0 ≤ (R : ℝ) := by exact_mod_cast hR0I
  have hsplitR : (b : ℝ) * (V : ℝ) + (R : ℝ) =
      (F : ℝ) * (U : ℝ) := by exact_mod_cast hsplit
  have hsmallR : (T : ℝ) * (R : ℝ) + (F : ℝ) * (V : ℝ) <
      (T : ℝ) * (V : ℝ) := by
    change (T : ℤ) * R + (F : ℤ) * (V : ℤ) <
      (T : ℤ) * (V : ℤ) at hsmall
    exact_mod_cast hsmall
  have hread : (F : ℝ) * ((U : ℝ) / (V : ℝ)) =
      (b : ℝ) + (R : ℝ) / (V : ℝ) := by
    field_simp [hV.ne']
    nlinarith only [hsplitR]
  have hgap : (R : ℝ) / (V : ℝ) + (F : ℝ) / (T : ℝ) < 1 := by
    calc
      _ = ((R : ℝ) * (T : ℝ) + (F : ℝ) * (V : ℝ)) /
          ((V : ℝ) * (T : ℝ)) := by
        field_simp [hV.ne', hT.ne'] <;> ring
      _ < 1 := (div_lt_iff₀ (mul_pos hV hT)).2 (by
        nlinarith only [hsmallR])
  have hlo : (b : ℝ) < (F : ℝ) * x := by
    have h := mul_lt_mul_of_pos_left hl hF
    rw [hread] at h
    have hr := div_nonneg hR0 hV.le
    linarith
  have hupper : (F : ℝ) * x ≤
      (b : ℝ) + (R : ℝ) / (V : ℝ) + (F : ℝ) / (T : ℝ) := by
    calc
      _ ≤ (F : ℝ) * ((U : ℝ) / (V : ℝ) + 1 / (T : ℝ)) :=
        mul_le_mul_of_nonneg_left hu hF.le
      _ = _ := by rw [mul_add, hread]; ring
  have hhi : (F : ℝ) * x < (b : ℝ) + 1 := by linarith
  intro z hz
  rw [hz] at hlo hhi
  have hloI : b < z := by exact_mod_cast hlo
  have hhiI : z < b + 1 := by exact_mod_cast hhi
  omega

/-- The exact rational root already defined in the existing package. -/
abbrev root (n : ℕ) : ℚ := determinantRoot 3 n

/-- Explicit formalization obligation, with a complete paper proof.
It concerns the actual determinant and actual Mathlib zeta value. -/
def DeterminantEnclosure : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (root n : ℝ) < oddZeta 1 ∧
      oddZeta 1 ≤ (root n : ℝ) + 1 / (errorDen n : ℝ)

/-- Specialize the literal arithmetic check to the existing determinant
root, with factorial clearing. Evaluation of the root is not asserted
to be efficient; the cofactor formula in the note supplies exact data. -/
def determinantCheck (k n : ℕ) : Bool :=
  rawCheck k.factorial (errorDen n) (root n).num (root n).den

/-- The finite seed uses the actual existing determinant at order two. -/
theorem determinantCheck_three_two : determinantCheck 3 2 = true := by
  let q : ℚ := ⟨4887, 4105, by decide, by decide⟩
  have hq : (4887 / 4105 : ℚ) = q := by
    change (q.num : ℚ) / (q.den : ℚ) = q
    exact Rat.num_div_den q
  have hnum : (4887 / 4105 : ℚ).num = 4887 := by
    rw [hq]
    rfl
  have hden : (4887 / 4105 : ℚ).den = 4105 := by
    rw [hq]
    rfl
  have hfactorial : Nat.factorial 3 = 6 := by decide
  have herror : errorDen 2 = 36 := by norm_num [errorDen]
  simpa only [determinantCheck, root, Zeta3ReciprocalCubes.determinantRoot_two,
    hnum, hden, hfactorial, herror] using rawCheck_six_rootTwo

theorem determinantCheck_sound (E : DeterminantEnclosure) (k n : ℕ)
    (hn : 1 ≤ n) (H : determinantCheck k n = true) :
    ∀ z : ℤ, (k.factorial : ℝ) * oddZeta 1 ≠ (z : ℝ) := by
  have hE := E n hn
  apply rawCheck_sound (oddZeta 1) k.factorial (errorDen n)
    (root n).num (root n).den
  · simpa only [Rat.cast_def] using hE.1
  · simpa only [Rat.cast_def] using hE.2
  · exact H

/-- A passing finite check excludes each rational whose denominator
divides this factorial; the displayed denominator bound is sufficient. -/
theorem ne_rat_of_determinantCheck (E : DeterminantEnclosure)
    (k n : ℕ) (hn : 1 ≤ n) (H : determinantCheck k n = true)
    (q : ℚ) (hq : q.den ≤ k) : oddZeta 1 ≠ (q : ℝ) := by
  obtain ⟨z, hz⟩ := FactorialSeparation.rational_factorial_integer q k hq
  intro he
  have h := determinantCheck_sound E k n hn H z
  apply h
  rw [he]
  exact hz

/-- Concrete finite consequence, still with the analytic enclosure
explicit: denominators at most three are excluded by the order-two root. -/
theorem ne_rat_den_le_three (E : DeterminantEnclosure)
    (q : ℚ) (hq : q.den ≤ 3) : oddZeta 1 ≠ (q : ℝ) :=
  ne_rat_of_determinantCheck E 3 2 (by decide)
    determinantCheck_three_two q hq

/-- OPEN: arbitrarily large factorial indices with a passing exact
determinant certificate. Finite checks do not prove this proposition. -/
def CofinalDeterminantCertificate : Prop :=
  ∀ N : ℕ, ∃ k n : ℕ, N ≤ k ∧ 1 ≤ n ∧ determinantCheck k n = true

/-- The receiving theorem does not supply either the analytic enclosure
proof or the independent cofinal arithmetic argument. -/
theorem ZETA3_IRRATIONAL_OF_COFINAL_DETERMINANT_CERTIFICATE
    (E : DeterminantEnclosure) (G : CofinalDeterminantCertificate) :
    Irrational (oddZeta 1) := by
  classical
  by_contra hn
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hn
  obtain ⟨k, n, hk, hnpos, hc⟩ := G q.den
  exact ne_rat_of_determinantCheck E k n hnpos hc q hk hq

end
end AttackOnZeta.Zeta3DeterminantCertificate
