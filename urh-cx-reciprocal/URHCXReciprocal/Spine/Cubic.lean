import URHCXReciprocal.Spine.CubicLocal
import URHCXReciprocal.Spine.Signal
import URHCXSpine.Spine.Products

set_option autoImplicit false
noncomputable section
namespace URHCXSpine.Reciprocal

/-! The first cubic arithmetic question, independent of the family plan.
The two removed primes 2 and 3 fail the congruence p % 3 = 1. -/

def weightAt (p v : ℕ) : ℕ :=
  if p % 3 = 1 ∧ (2 : ℕ)^((p-1)/3) % p ≠ 1 then
    localWeight v
  else inactiveWeight v

theorem weightAt_pos (p : ℕ) {v : ℕ} (hv : 0 < v) :
    weightAt p v =
      if p % 3 = 1 ∧ (2 : ℕ)^((p-1)/3) % p ≠ 1 then 3*v else 0 := by
  simp only [weightAt, localWeight_of_pos hv, inactiveWeight_of_pos hv]

theorem weightAt_bound (p v : ℕ) : 2 * weightAt p v ≤ (v+1)*(v+2) := by
  unfold weightAt
  split
  · exact localWeight_bound v
  · exact inactiveWeight_bound v

def cubicWeight (m : ℕ) : ℕ :=
  if m = 0 then 0 else
    ∏ p ∈ m.primeFactors, weightAt p (m.factorization p)

def cubicSum (x : ℕ) : ℕ :=
  ∑ m ∈ Finset.range x, cubicWeight m * (x-m)

def cubicGap (m : ℕ) : ℕ :=
  cubicSum (2*m^4) - 4*cubicSum (m^4)

def signedGap (m : ℕ) : ℝ :=
  (cubicSum (2*m^4) : ℝ) - ((4*cubicSum (m^4) : ℕ) : ℝ)

/-- The input (C). The natural difference takes a positive part. -/
def CX_CubicReciprocal : Prop :=
  ∀ h : ℕ, 0 < h → ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    cubicGap m ^ h ≤ m^(6*h+1)

/-- An exact alternative without raising the positive part to a power. -/
def CubicRootBound : Prop :=
  ∀ h : ℕ, 0 < h → ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    cubicSum (2*m^4) ≤ 4*cubicSum (m^4) + floorRoot h (m^(6*h+1))

theorem cubic_root_iff : CX_CubicReciprocal ↔ CubicRootBound := by
  constructor
  · intro test h hh
    obtain ⟨M, bound⟩ := test h hh
    refine ⟨M, ?_⟩
    intro m hm
    have le := le_floorRoot hh (bound m hm)
    unfold cubicGap at le
    omega
  · intro test h hh
    obtain ⟨M, bound⟩ := test h hh
    refine ⟨M, ?_⟩
    intro m hm
    have le : cubicGap m ≤ floorRoot h (m^(6*h+1)) := by
      unfold cubicGap
      have b := bound m hm
      omega
    exact (Nat.pow_le_pow_left le h).trans (floorRoot_pow_le hh _)

private theorem positive_cast {x y : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    ((x-y : ℕ) : ℝ) ≤ r ↔ (x : ℝ) - (y : ℝ) ≤ r := by
  by_cases h : y ≤ x
  · rw [Nat.cast_sub h]
  · have le : (x : ℝ) ≤ y := by exact_mod_cast (le_of_not_ge h)
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero]
    exact iff_of_true hr (le_trans (sub_nonpos.mpr le) hr)

private theorem sixth_power {h : ℕ} (hh : 0 < h) (m : ℕ) :
    ((m : ℝ)^((6 : ℝ) + 1/(h : ℝ)))^h = (m : ℝ)^(6*h+1 : ℕ) := by
  have hp : (0 : ℝ) < h := by exact_mod_cast hh
  have expo : ((6 : ℝ) + 1/(h : ℝ)) * (h : ℝ) = ((6*h+1 : ℕ) : ℝ) := by
    push_cast
    field_simp <;> ring
  rw [← Real.rpow_natCast ((m : ℝ)^((6 : ℝ) + 1/(h : ℝ))) h,
      ← Real.rpow_mul (by positivity : 0 ≤ (m : ℝ)),
      expo, Real.rpow_natCast]

private theorem undo_power {h : ℕ} (hh : 0 < h) (x : ℝ) (hx : 0 ≤ x) :
    (x^h)^(1 / (h : ℝ)) = x := by
  have hp : (0 : ℝ) < h := by exact_mod_cast hh
  rw [← Real.rpow_natCast x h, ← Real.rpow_mul hx,
      show (h : ℝ) * (1 / (h : ℝ)) = 1 by field_simp, Real.rpow_one]

theorem cubic_pointwise_iff (m : ℕ) {h : ℕ} (hh : 0 < h) :
    cubicGap m ^ h ≤ m^(6*h+1) ↔
      signedGap m ≤ (m : ℝ)^((6 : ℝ) + 1/(h : ℝ)) := by
  unfold signedGap
  rw [← positive_cast (by positivity : 0 ≤ (m : ℝ)^((6 : ℝ) + 1/(h : ℝ)))]
  change cubicGap m ^ h ≤ m^(6*h+1) ↔
    (cubicGap m : ℝ) ≤ (m : ℝ)^((6 : ℝ) + 1/(h : ℝ))
  have hp : (0 : ℝ) < h := by exact_mod_cast hh
  constructor
  · intro bound
    have realBound : (cubicGap m : ℝ)^h ≤ (m : ℝ)^(6*h+1 : ℕ) := by
      exact_mod_cast bound
    rw [← sixth_power hh m] at realBound
    have lifted := Real.rpow_le_rpow (by positivity) realBound
      (by positivity : 0 ≤ 1/(h : ℝ))
    rw [undo_power hh (cubicGap m : ℝ) (by positivity),
        undo_power hh ((m : ℝ)^((6 : ℝ) + 1/(h : ℝ))) (by positivity)] at lifted
    exact lifted
  · intro bound
    have realBound := pow_le_pow_left₀ (by positivity) bound h
    rw [sixth_power hh m] at realBound
    exact_mod_cast realBound

def CubicEnvelope : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    signedGap m ≤ (m : ℝ)^((6 : ℝ)+δ)

/-- The exceptional cutoff may depend on the exponent in both directions. -/
theorem cubic_envelope_iff : CX_CubicReciprocal ↔ CubicEnvelope := by
  constructor
  · intro test δ hδ
    obtain ⟨h, hd⟩ := exists_nat_gt (1/δ)
    have hp : (0 : ℝ) < h := lt_trans (by positivity) hd
    have hh : 0 < h := by exact_mod_cast hp
    have small : 1/(h : ℝ) ≤ δ := by
      apply (div_le_iff₀ hp).mpr
      rw [mul_comm]
      exact ((div_lt_iff₀ hδ).mp hd).le
    obtain ⟨M, bound⟩ := test h hh
    refine ⟨M+1, ?_⟩
    intro m hm
    have one : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    exact ((cubic_pointwise_iff m hh).mp (bound m (by omega))).trans
      (Real.rpow_le_rpow_of_exponent_le one (by linarith only [small]))
  · intro test h hh
    have hp : (0 : ℝ) < h := by exact_mod_cast hh
    obtain ⟨M, bound⟩ := test (1/(h : ℝ)) (by positivity)
    exact ⟨M, fun m hm => (cubic_pointwise_iff m hh).mpr (bound m hm)⟩

/-- B is the quadratic zeta. F is the nontrivial cubic Hecke function. -/
def cubicTest (B F : Row) (code : ℕ → ℤ × ℤ) : Test where
  b := fun m => (cubicWeight m : ℂ)
  poles := [1]
  refOrd := B.order
  newOrd := F.order
  rounded := code

end URHCXSpine.Reciprocal
end
