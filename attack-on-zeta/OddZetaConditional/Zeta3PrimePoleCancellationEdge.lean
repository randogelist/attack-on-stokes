import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
# Rational local integrality and anchored pole cancellation

Local integrality at p means that the reduced rational denominator is
not divisible by p. Prime denominator divisibility proves closure under
addition, subtraction, and multiplication. The anchored combination
cancels a common pole with the two prescribed residues exactly.

This independent arithmetic edge imports no zeta roots, cube dilation,
analytic estimate, or irrationality theorem. In particular it does not
assert the actual-family congruences needed for a later bridge.

PREPARED_SOURCE: static preparation only; no native result is claimed
for this new module.
-/

set_option autoImplicit false

namespace AttackOnZeta.Zeta3PrimePoleCancellationEdge

/-- A rational number belongs to the localization of the integers at p
when its reduced denominator is prime to p. -/
def LocallyIntegral (p : ℕ) (q : ℚ) : Prop :=
  ¬ p ∣ q.den

theorem locallyIntegral_add {p : ℕ} (hp : Nat.Prime p)
    {a b : ℚ} (ha : LocallyIntegral p a) (hb : LocallyIntegral p b) :
    LocallyIntegral p (a + b) := by
  change ¬ p ∣ (a + b).den
  intro h
  exact hp.not_dvd_mul ha hb (h.trans (Rat.add_den_dvd a b))

theorem locallyIntegral_sub {p : ℕ} (hp : Nat.Prime p)
    {a b : ℚ} (ha : LocallyIntegral p a) (hb : LocallyIntegral p b) :
    LocallyIntegral p (a - b) := by
  change ¬ p ∣ (a - b).den
  intro h
  exact hp.not_dvd_mul ha hb (h.trans (Rat.sub_den_dvd a b))

theorem locallyIntegral_mul {p : ℕ} (hp : Nat.Prime p)
    {a b : ℚ} (ha : LocallyIntegral p a) (hb : LocallyIntegral p b) :
    LocallyIntegral p (a * b) := by
  change ¬ p ∣ (a * b).den
  intro h
  exact hp.not_dvd_mul ha hb (h.trans (Rat.mul_den_dvd a b))

/-- The two-anchor rational combination. Division is totalized, so the
algebraic identities below also cover coincident anchors. -/
def anchored (A B x y : ℚ) : ℚ :=
  (B * x - A * y) / (B - A)

/-- The common pole cancels without a nonzero assumption on its scale.
This is an exact rational identity, including t = 0. -/
theorem anchored_cancel_pole (A B t u v : ℚ) :
    anchored A B (A / t + u) (B / t + v) = anchored A B u v := by
  simp only [anchored, div_eq_mul_inv]
  ring

/-- Local-integral anchors and residuals give a local-integral output
provided that the reciprocal anchor difference is also local-integral. -/
theorem anchored_locallyIntegral {p : ℕ} (hp : Nat.Prime p)
    (A B u v : ℚ)
    (hA : LocallyIntegral p A) (hB : LocallyIntegral p B)
    (hu : LocallyIntegral p u) (hv : LocallyIntegral p v)
    (hInv : LocallyIntegral p (B - A)⁻¹) :
    LocallyIntegral p (anchored A B u v) := by
  unfold anchored
  rw [div_eq_mul_inv]
  exact locallyIntegral_mul hp
    (locallyIntegral_sub hp
      (locallyIntegral_mul hp hB hu)
      (locallyIntegral_mul hp hA hv))
    hInv

/-- The pole-bearing inputs themselves need not be local-integral. -/
theorem anchored_cancel_pole_locallyIntegral {p : ℕ} (hp : Nat.Prime p)
    (A B t u v : ℚ)
    (hA : LocallyIntegral p A) (hB : LocallyIntegral p B)
    (hu : LocallyIntegral p u) (hv : LocallyIntegral p v)
    (hInv : LocallyIntegral p (B - A)⁻¹) :
    LocallyIntegral p (anchored A B (A / t + u) (B / t + v)) := by
  rw [anchored_cancel_pole]
  exact anchored_locallyIntegral hp A B u v hA hB hu hv hInv

/-- Replacing each input by its scaled residual does not change the
anchored output. This supplies only the algebraic readout; it does not
assert local integrality of either residual. -/
theorem anchored_residual_identity (A B t x y : ℚ) (ht : t ≠ 0) :
    anchored A B x y =
      anchored A B ((t * x - A) / t) ((t * y - B) / t) := by
  unfold anchored
  apply congrArg (fun z : ℚ => z / (B - A))
  field_simp [ht] <;> ring

end AttackOnZeta.Zeta3PrimePoleCancellationEdge
