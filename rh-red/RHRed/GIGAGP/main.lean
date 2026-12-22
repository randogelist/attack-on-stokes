import RHRed.GIGAGP.Spine.Norm
import RHRed.GIGAGP.Spine.FitFamily
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Logarithmic deficiency from signed heights

The arithmetic identity applies to any prime-supported table. The height
bound needs a rational product of conjugates in lowest terms, a local row
comparison on the deficient primes and an auxiliary scalar with the stated
bounds. The fit-family version supplies the signed height and the aggregate
projection allowance. No zeta zero-location hypothesis is used here.
-/

set_option autoImplicit false

namespace GPArithmetic
open Finset Real
noncomputable section

variable {b : ℕ} {a : ℤ} {κ : ℕ →₀ ℕ} {W P : ℂ} {I : Type*} {R : ℝ}

/-- The exact correction for an arbitrary exponent table. For a table
rounded down from the index cost this is just the rounding loss. -/
def correction (n : ℝ) (e : ℕ → ℝ) (κ : ℕ →₀ ℕ) (p : ℕ) : ℝ :=
  2 * e p - (κ p : ℝ) * log (p : ℝ) / n

/-- Extra nonnegative allowances may increase the integer exponent. -/
theorem correction_lt {n : ℝ} (hn : 0 < n) (e : ℕ → ℝ) {p : ℕ} (hp : p.Prime)
    (hk : ⌊2 * n * e p / log (p : ℝ)⌋₊ ≤ κ p) :
    correction n e κ p < log (p : ℝ) / n := by
  have hl : 0 < log (p : ℝ) := log_pos (by exact_mod_cast hp.one_lt)
  have he : 2 * n * e p / log (p : ℝ) < (κ p : ℝ) + 1 :=
    (Nat.lt_floor_add_one _).trans_le (add_le_add (Nat.cast_le.mpr hk) le_rfl)
  rw [div_lt_iff₀ hl] at he
  rw [correction, sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hn]
  linarith only [he]

/-- S is precisely the set of prime divisors of the residual. -/
theorem deficiency_bound (s : Finset I) (σ : I → ℂ ≃+* ℂ) (hs : 0 < s.card)
    (e proj : ℕ → ℝ) {Y : PrimePadicIso → ℂ} {L : ℝ}
    (hb : b ≠ 0) (hκ : ∀ p ∈ κ.support, Nat.Prime p)
    (hcop : Nat.Coprime a.natAbs b) (hrel : (∏ j ∈ s, σ j W) * (b : ℂ) = (a : ℂ))
    (hY : HeightLe L Y) (hP : P ≠ 0)
    (harch : ∀ τ : ℂ ≃+* ℂ, ‖τ P‖ ≤ exp R)
    (hint : ∀ i : PrimePadicIso, i.1.val ∈ (b.factorization - κ).support → ‖i.2 P‖ ≤ 1)
    (hfloor : ∀ i : PrimePadicIso, i.1.val ∉ (b.factorization - κ).support →
      ‖i.2 P‖ ≤ ‖i.2 (Y i)‖ ^ 2)
    (hrow : ∀ i : PrimePadicIso, i.1.val ∈ (b.factorization - κ).support →
      ‖i.2 W‖ ≤ ‖i.2 (Y i)‖ * exp (2 * e i.1.val + proj i.1.val)) :
    log (residual b κ : ℝ) / (s.card : ℝ) ≤
      L + R / 2 + (∑ p ∈ (b.factorization - κ).support, correction s.card e κ p) +
      (∑ p ∈ (b.factorization - κ).support, proj p) := by
  have hn : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hs
  have hS : ∀ p ∈ (b.factorization - κ).support, Nat.Prime p :=
    fun _ hp => prime_of_deficit_mem hp
  have hw := selected_height (fun p => 2 * e p + proj p) hS hY hP harch hint hfloor hrow
  have hmass := denominator_sum_le hb hcop hrel (selected_product s σ hw)
  rw [← mul_sum, sum_add_distrib, ← mul_sum] at hmass
  rw [log_residual_eq_sum hb hκ]
  simp only [correction, sub_mul, sum_sub_distrib, ← sum_div, ← mul_sum]
  field_simp
  linarith only [hmass]

/-- At d = rowDim · (r + k), this gives the coarse projection bound from B₀.
The norm relation, comparison and auxiliary scalar are still explicit inputs. -/
theorem fit_deficiency_bound {Q : Parameters} {D : Data Q}
    {θ : PrimePadicIso → D.MFoldTwist} (o : D.IsFitFamily θ)
    {J : Type*} (t : Finset J) (u : J → RamifiedUse D)
    (A : Finset D.LiftIndex) {d : ℝ} (hd : 0 ≤ d)
    (s : Finset I) (σ : I → ℂ ≃+* ℂ) (hs : 0 < s.card) (e : ℕ → ℝ)
    (hb : b ≠ 0) (hκ : ∀ p ∈ κ.support, Nat.Prime p)
    (hcop : Nat.Coprime a.natAbs b) (hrel : (∏ j ∈ s, σ j W) * (b : ℂ) = (a : ℂ))
    (hP : P ≠ 0) (harch : ∀ τ : ℂ ≃+* ℂ, ‖τ P‖ ≤ exp R)
    (hint : ∀ i : PrimePadicIso, i.1.val ∈ (b.factorization - κ).support → ‖i.2 P‖ ≤ 1)
    (hfloor : ∀ i : PrimePadicIso, i.1.val ∉ (b.factorization - κ).support →
      ‖i.2 P‖ ≤ ‖i.2 (inverseProduct θ t u i)‖ ^ 2)
    (hrow : ∀ i : PrimePadicIso, i.1.val ∈ (b.factorization - κ).support →
      ‖i.2 W‖ ≤ ‖i.2 (inverseProduct θ t u i)‖ *
        exp (2 * e i.1.val + projectionCost o A d i.1.val)) :
    log (residual b κ : ℝ) / (s.card : ℝ) ≤
      inverseCost t u + R / 2 +
      (∑ p ∈ (b.factorization - κ).support, correction s.card e κ p) +
      d * ((A.card : ℝ) * D.B₀) := by
  refine (deficiency_bound s σ hs e (projectionCost o A d) hb hκ hcop hrel
    (inverseProduct_height o t u) hP harch hint hfloor hrow).trans ?_
  exact add_le_add le_rfl (projection_sum_le o A hd (fun _ hp => prime_of_deficit_mem hp))

end
end GPArithmetic

#print axioms GPArithmetic.GIGA_GP_iff
#print axioms GPArithmetic.log_residual_eq_sum
#print axioms GPArithmetic.correction_lt
#print axioms GPArithmetic.common_fit_bounds
#print axioms GPArithmetic.deficiency_bound
#print axioms GPArithmetic.fit_deficiency_bound
