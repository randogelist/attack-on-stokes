import AttackOnCollatz.DyadicAffine27
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Two-adic descent from expanding affine return rules

For an affine transition

    D * m = A * n + C

with `D ≤ A`, define the nonnegative fixed-point defect

    Δ(x) = (A - D) * x + C.

A direct calculation gives

    D * Δ(m) = A * Δ(n).

When `D = 2^k`, `k > 0`, and `A` is odd, the two-adic valuation of `Δ`
strictly decreases from `n` to `m`. This is the arithmetic kernel needed to
turn expanding same-phase affine rules into depth edges of a lexicographic
first-return certificate.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-- Nonnegative fixed-point defect for an expanding affine rule. -/
def expansionDefect (A D C n : ℕ) : ℕ :=
  (A - D) * n + C

/-- The affine rule transports the fixed-point defect multiplicatively. -/
theorem expansionDefect_transport
    {A D C m n : ℕ}
    (hDA : D ≤ A)
    (haffine : D * m = A * n + C) :
    D * expansionDefect A D C m =
      A * expansionDefect A D C n := by
  let gap := A - D
  have hA : A = D + gap := by
    dsimp [gap]
    omega
  have haffine' : D * m = (D + gap) * n + C := by
    rw [← hA]
    exact haffine
  calc
    D * expansionDefect A D C m = D * (gap * m + C) := by
      simp [expansionDefect, gap]
    _ = gap * (D * m) + D * C := by ring
    _ = gap * ((D + gap) * n + C) + D * C := by
      rw [haffine']
    _ = (D + gap) * (gap * n + C) := by ring
    _ = A * expansionDefect A D C n := by
      rw [hA]
      simp [expansionDefect, gap]

/-- A dyadic multiplicative transport by an odd factor strictly decreases
`padicValNat 2`. -/
theorem padicValNat_two_lt_of_dyadic_transport
    {k A targetDefect sourceDefect : ℕ}
    (hk : 0 < k)
    (hAodd : ¬ 2 ∣ A)
    (htarget : targetDefect ≠ 0)
    (hsource : sourceDefect ≠ 0)
    (htransport : 2 ^ k * targetDefect = A * sourceDefect) :
    padicValNat 2 targetDefect < padicValNat 2 sourceDefect := by
  have hA : A ≠ 0 := by
    intro hzero
    subst A
    exact hAodd (dvd_zero 2)
  have hv := congrArg (padicValNat 2) htransport
  rw [padicValNat.mul (by positivity) htarget,
      padicValNat.prime_pow,
      padicValNat.mul hA hsource,
      padicValNat.eq_zero_of_not_dvd hAodd] at hv
  simp only [Nat.zero_add] at hv
  omega

/-- Expanding dyadic affine rules strictly decrease the two-adic valuation of
the fixed-point defect. -/
theorem expansionDefect_padicValNat_two_decreases
    {k A C m n : ℕ}
    (hk : 0 < k)
    (hAodd : ¬ 2 ∣ A)
    (hExpand : 2 ^ k ≤ A)
    (haffine : 2 ^ k * m = A * n + C)
    (htarget : expansionDefect A (2 ^ k) C m ≠ 0)
    (hsource : expansionDefect A (2 ^ k) C n ≠ 0) :
    padicValNat 2 (expansionDefect A (2 ^ k) C m) <
      padicValNat 2 (expansionDefect A (2 ^ k) C n) := by
  apply padicValNat_two_lt_of_dyadic_transport
    hk hAodd htarget hsource
  exact expansionDefect_transport hExpand haffine

/-- Fixed-point defect attached to a canonical dyadic prefix rule. -/
def prefixExpansionDefect (k r n : ℕ) : ℕ :=
  expansionDefect
    (prefixNumerator k r) (prefixDenominator k) (prefixShift k r) n

/-- A positive expanding dyadic prefix strictly decreases its canonical defect
valuation whenever the source and target defects are nonzero. -/
theorem prefixExpansionDefect_padicValNat_two_decreases
    {k r m n : ℕ}
    (hk : 0 < k)
    (hExpand : prefixDenominator k ≤ prefixNumerator k r)
    (haffine :
      prefixDenominator k * m =
        prefixNumerator k r * n + prefixShift k r)
    (htarget : prefixExpansionDefect k r m ≠ 0)
    (hsource : prefixExpansionDefect k r n ≠ 0) :
    padicValNat 2 (prefixExpansionDefect k r m) <
      padicValNat 2 (prefixExpansionDefect k r n) := by
  apply expansionDefect_padicValNat_two_decreases
    (A := prefixNumerator k r) (C := prefixShift k r)
    hk
  · unfold prefixNumerator
    intro hdiv
    have h23 : 2 ∣ 3 :=
      (show Nat.Prime 2 by norm_num).dvd_of_dvd_pow hdiv
    norm_num at h23
  · exact hExpand
  · exact haffine
  · exact htarget
  · exact hsource

end AttackOnCollatz
