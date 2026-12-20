import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BX01. The integer matrix step

For a box of side length `L + 1`, each row sum lies in the integer interval
`[-B, B]` with `B = (#columns) * H * L`. Shift that interval to start at zero.
Its cardinality fits into the square of the side length, so the strict
dimension inequality forces a collision even when there are no rows.
-/

namespace OddZetaTwoThirds

private theorem box_count {r m t L : ℕ} (hdim : 2 * r < m) (hL : L = 4 * t + 1) :
    (2 * (t * L) + 1) ^ r < (L + 1) ^ m := by
  have hbase : 2 * (t * L) + 1 ≤ (L + 1) ^ 2 := by
    have h := Nat.mul_le_mul_right L (show 2 * t ≤ L by omega)
    nlinarith
  calc
    _ ≤ ((L + 1) ^ 2) ^ r := pow_le_pow_left₀ (Nat.zero_le _) hbase r
    _ = (L + 1) ^ (2 * r) := (pow_mul _ _ _).symm
    _ < _ := pow_lt_pow_right₀ (by omega) hdim

private theorem row_bound {C : Type*} [Fintype C] {K L : ℕ}
    (a : C → ℤ) (ha : ∀ j, |a j| ≤ (K : ℤ)) (x : C → Fin (L + 1)) :
    |∑ j, a j * ((x j).val : ℤ)| ≤ ((Fintype.card C * K * L : ℕ) : ℤ) := by
  calc
    _ ≤ ∑ j, |a j * ((x j).val : ℤ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : C, (K : ℤ) * L := by
      refine Finset.sum_le_sum ?_
      intro j _
      rw [abs_mul, abs_of_nonneg (show 0 ≤ ((x j).val : ℤ) by positivity)]
      have hx : ((x j).val : ℤ) ≤ (L : ℤ) := by
        exact_mod_cast Nat.lt_succ_iff.mp (x j).isLt
      exact mul_le_mul (ha j) hx (by positivity) (by positivity)
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

private def encodeRow (B : ℕ) (u : ℤ) (hu : |u| ≤ (B : ℤ)) : Fin (2 * B + 1) :=
  ⟨(u + (B : ℤ)).toNat, by
    obtain ⟨hlo, hhi⟩ := abs_le.mp hu
    omega⟩

private theorem encodeRow_eq {B : ℕ} {u v : ℤ}
    (hu : |u| ≤ (B : ℤ)) (hv : |v| ≤ (B : ℤ))
    (h : encodeRow B u hu = encodeRow B v hv) : u = v := by
  have hu' := (abs_le.mp hu).1
  have hv' := (abs_le.mp hv).1
  have e : (u + (B : ℤ)).toNat = (v + (B : ℤ)).toNat := congrArg Fin.val h
  omega

/-- The small nonzero integer kernel vector used after clearing the rows in BX01. -/
theorem bx01_small_kernel {R : Type*} {C : Type*} [Fintype R] [Fintype C]
    (A : R → C → ℤ) {H : ℤ} (hH : 0 ≤ H)
    (hA : ∀ i j, |A i j| ≤ H) (hdim : 2 * Fintype.card R < Fintype.card C) :
    ∃ g : C → ℤ, g ≠ 0 ∧ (∀ i, ∑ j, A i j * g j = 0) ∧
      ∀ j, |g j| ≤ 4 * (Fintype.card C : ℤ) * H + 1 := by
  classical
  let K := H.toNat
  have hK : (K : ℤ) = H := Int.toNat_of_nonneg hH
  have ha : ∀ i j, |A i j| ≤ (K : ℤ) := by
    rw [hK]
    exact hA
  let L := 4 * (Fintype.card C * K) + 1
  let B := Fintype.card C * K * L
  let f : (C → Fin (L + 1)) → R → Fin (2 * B + 1) :=
    fun x i => encodeRow B _ (row_bound (A i) (ha i) x)
  have hc : Fintype.card (R → Fin (2 * B + 1)) < Fintype.card (C → Fin (L + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact box_count (t := Fintype.card C * K) (L := L) hdim rfl
  obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  refine ⟨fun j => ((x j).val : ℤ) - ((y j).val : ℤ), ?_, ?_, ?_⟩
  · intro h
    apply hxy
    funext j
    apply Fin.ext
    have e : ((x j).val : ℤ) - ((y j).val : ℤ) = 0 := congrFun h j
    omega
  · intro i
    have e : (∑ j, A i j * ((x j).val : ℤ)) = (∑ j, A i j * ((y j).val : ℤ)) :=
      encodeRow_eq (row_bound (A i) (ha i) x) (row_bound (A i) (ha i) y) (congrFun hf i)
    simp only [mul_sub, Finset.sum_sub_distrib, e, sub_self]
  · intro j
    have hL : (L : ℤ) = 4 * (Fintype.card C : ℤ) * H + 1 := by
      dsimp only [L]
      push_cast
      rw [hK, mul_assoc]
    simp only [← hL, abs_le]
    have hx := (x j).isLt
    have hy := (y j).isLt
    omega

end OddZetaTwoThirds
