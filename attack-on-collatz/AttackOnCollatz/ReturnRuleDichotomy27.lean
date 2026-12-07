import AttackOnCollatz.AffineDefectValuation

/-!
# Contracting versus defect-descent first-return rules

For an affine return rule

    D * m = A * n + C,

the multiplicative coefficient has two cases.

* If `A < D`, then every source above the explicit threshold
  `C < (D - A) * n` satisfies `m < n`.
* If `D ≤ A`, `D = 2^k` with `k > 0`, and `A` is odd, the two-adic valuation
  of the fixed-point defect decreases, provided both defects are nonzero.

Every canonical dyadic first-return rule falls into one of these two cases.
Finite small-source exceptions in the contracting case remain explicit.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-- A contracting affine rule is numerically descending above its exact finite
threshold. -/
theorem affineRule_lt_of_contracting
    {A D C m n : ℕ}
    (hContract : A < D)
    (hThreshold : C < (D - A) * n)
    (haffine : D * m = A * n + C) :
    m < n := by
  let gap := D - A
  have hD : D = A + gap := by
    dsimp [gap]
    omega
  by_contra hnot
  have hnm : n ≤ m := by omega
  have hmul : D * n ≤ D * m := Nat.mul_le_mul_left D hnm
  rw [haffine, hD, add_mul] at hmul
  have hgap : gap * n ≤ C := by omega
  exact (not_lt_of_ge hgap) hThreshold

/-- Contracting canonical dyadic prefixes descend above their computable
threshold. -/
theorem prefixRule_lt_of_contracting
    {k r m n : ℕ}
    (hContract : prefixNumerator k r < prefixDenominator k)
    (hThreshold :
      prefixShift k r <
        (prefixDenominator k - prefixNumerator k r) * n)
    (haffine :
      prefixDenominator k * m =
        prefixNumerator k r * n + prefixShift k r) :
    m < n :=
  affineRule_lt_of_contracting hContract hThreshold haffine

/-- Every first return carries one canonical dyadic rule, and that rule is
classified as contracting or expanding. -/
theorem firstReturn27_has_contracting_or_expanding_rule {m n : ℕ}
    (hret : FirstReturn27 m n) :
    ∃ k : ℕ, 0 < k ∧
      let r := n % prefixDenominator k
      prefixDenominator k * m =
          prefixNumerator k r * n + prefixShift k r ∧
        (prefixNumerator k r < prefixDenominator k ∨
          prefixDenominator k ≤ prefixNumerator k r) := by
  obtain ⟨k, hk, haffine⟩ := firstReturn27_has_dyadic_affine_rule hret
  refine ⟨k, hk, ?_⟩
  dsimp
  exact ⟨haffine, lt_or_ge _ _⟩

/-- Complete local rule dichotomy: a contracting rule descends above its finite
threshold, while an expanding rule has the previously proved fixed-point
valuation descent whenever its defects are nonzero. -/
theorem prefixRule_numeric_or_defect_descent
    {k r m n : ℕ}
    (hk : 0 < k)
    (haffine :
      prefixDenominator k * m =
        prefixNumerator k r * n + prefixShift k r) :
    (prefixNumerator k r < prefixDenominator k ∧
        (prefixShift k r <
          (prefixDenominator k - prefixNumerator k r) * n → m < n)) ∨
      (prefixDenominator k ≤ prefixNumerator k r ∧
        (prefixExpansionDefect k r m ≠ 0 →
          prefixExpansionDefect k r n ≠ 0 →
          padicValNat 2 (prefixExpansionDefect k r m) <
            padicValNat 2 (prefixExpansionDefect k r n))) := by
  rcases lt_or_ge (prefixNumerator k r) (prefixDenominator k) with hlt | hge
  · left
    refine ⟨hlt, ?_⟩
    intro hthreshold
    exact prefixRule_lt_of_contracting hlt hthreshold haffine
  · right
    refine ⟨hge, ?_⟩
    intro htarget hsource
    exact prefixExpansionDefect_padicValNat_two_decreases
      hk hge haffine htarget hsource

end AttackOnCollatz
