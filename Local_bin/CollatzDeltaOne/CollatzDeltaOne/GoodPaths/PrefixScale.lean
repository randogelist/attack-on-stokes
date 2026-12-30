import CollatzDeltaOne.GoodPaths.PrefixDyadic

/-!
Absorb the power of two in the explicit threshold into the cutoff.
The identities first use abstract indices so that no large power
is expanded in the proofs of cancellation.
-/
namespace CollatzDeltaOne.GoodPaths
noncomputable section
set_option autoImplicit false

/-- Shift the cutoff by D while keeping the numerator at scale n. -/
def ScaledFloor (s : ℝ) (D : ℕ) : Prop :=
  ∀ n : ℕ, ∃ j T : ℕ,
    strictNumerator s (2^n) ≤ (witnessed (2^(n+D+j)) T).card / 2^j

private theorem scale_numerator (r : ℝ) (D n : ℕ) :
    strictNumerator (r * ((2^D:ℕ):ℝ)) (2^n) =
      strictNumerator r (2^(n+D)) := by
  unfold strictNumerator
  rw [pow_add (2:ℕ) n D, Nat.cast_mul, mul_assoc, mul_comm ((2^D:ℕ):ℝ)]

private theorem strict_growth {r : ℝ} (hr : 0 < r) (n D : ℕ) :
    strictNumerator r (2^n) * 2^D ≤ strictNumerator r (2^(n+D)) := by
  have hh : (strictNumerator r (2^n) : ℝ) < r * ((2^n:ℕ):ℝ) :=
    (le_strictNumerator_iff hr (by positivity : 0 < (2:ℕ)^n) _).mp le_rfl
  apply (le_strictNumerator_iff hr (by positivity : 0 < (2:ℕ)^(n+D)) _).mpr
  rw [pow_add (2:ℕ) n D, Nat.cast_mul, Nat.cast_mul, ← mul_assoc]
  exact mul_lt_mul_of_pos_right hh (Nat.cast_pos.mpr (by positivity))

/-- The later scales recover every omitted test by increasing j by D. -/
theorem dyadic_iff_scaled {r : ℝ} (hr : 0 < r) (D : ℕ) :
    DyadicFloor r ↔ ScaledFloor (r * ((2^D:ℕ):ℝ)) D := by
  constructor
  · intro h n
    obtain ⟨j,T,hT⟩ := h (n+D)
    refine ⟨j,T,?_⟩
    rw [scale_numerator]
    exact hT
  · intro h n
    obtain ⟨j,T,hT⟩ := h n
    rw [scale_numerator] at hT
    have hm := (Nat.le_div_iff_mul_le (by positivity : 0 < (2:ℕ)^j)).mp
      ((strict_growth hr n D).trans hT)
    refine ⟨D+j,T,?_⟩
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < (2:ℕ)^(D+j))).mpr
    rw [pow_add (2:ℕ) D j, ← Nat.mul_assoc, ← Nat.add_assoc n D j]
    exact hm

private def offsetAt (q l : ℕ) : ℕ := 2*(q*l) - q

private def reducedAt (c : ℝ) (q l : ℕ) : ℝ := c * (l:ℝ)^q

/-- The Q powers of 2 in (2L)^Q cancel before shifting the cutoff. -/
def scaleOffset : ℕ := offsetAt Q L

def scaledLower : ℝ := reducedAt (99 / (2000 * Real.log (4/3))) Q L

private theorem cancel_scale (c : ℝ) (q l : ℕ) (hl : 1 ≤ l) :
    c * ((2*(l:ℝ))^q / (4:ℝ)^(q*l)) * ((2^(2*(q*l)-q):ℕ):ℝ) =
      c * (l:ℝ)^q := by
  have hq : q ≤ q*l := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left q hl
  have he : q + (2*(q*l)-q) = 2*(q*l) :=
    Nat.add_sub_of_le (hq.trans (by rw [two_mul]; exact Nat.le_add_right _ _))
  have hp : (2:ℝ)^q * ((2^(2*(q*l)-q):ℕ):ℝ) = (4:ℝ)^(q*l) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add, he, pow_mul]
    rw [show (2:ℝ)^2 = 4 by norm_num]
  rw [mul_pow, mul_assoc c, div_mul_eq_mul_div, mul_right_comm ((2:ℝ)^q),
    hp, mul_comm ((4:ℝ)^(q*l)), mul_div_cancel_right₀ ((l:ℝ)^q) (by positivity : (4:ℝ)^(q*l) ≠ 0)]

-- Rewrite the offset before specialization. In particular the result type
-- contains the argument d itself on both sides of the final application.
private theorem transfer_scale (r s c : ℝ) (d q l : ℕ) (hl : 1 ≤ l)
    (hr : r = c * ((2*(l:ℝ))^q / (4:ℝ)^(q*l)))
    (hd : d = offsetAt q l) (hs : s = reducedAt c q l) :
    r * ((2^d:ℕ):ℝ) = s := by
  rw [hr, hd, hs]
  unfold offsetAt reducedAt
  exact cancel_scale c q l hl

private theorem one_le_three_pow (n : ℕ) : 1 ≤ (3:ℕ)^n :=
  Nat.pow_pos (by decide : 0 < (3:ℕ))

theorem lower_scaled : lower * ((2^scaleOffset:ℕ):ℝ) = scaledLower :=
  transfer_scale lower scaledLower (99 / (2000 * Real.log (4/3))) scaleOffset Q L
    (one_le_three_pow (2^34)) lower_formula (Eq.refl scaleOffset) (Eq.refl scaledLower)

/-- No powers of four occur in the threshold on the right. -/
theorem explicit_iff_scaled :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY ↔ ScaledFloor scaledLower scaleOffset := by
  have h := dyadic_iff_scaled lower_pos scaleOffset
  rw [lower_scaled] at h
  exact explicit_iff_dyadic.trans h

#print axioms CollatzDeltaOne.GoodPaths.lower_scaled
#print axioms CollatzDeltaOne.GoodPaths.explicit_iff_scaled

end
end CollatzDeltaOne.GoodPaths
