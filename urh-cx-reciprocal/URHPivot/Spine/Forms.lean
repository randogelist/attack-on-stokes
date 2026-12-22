import URHConditional.Spine.Grid
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Exact rational quadratic forms. This module has no family or analytic inputs. -/
set_option autoImplicit false

namespace URHConditional.Pivot

abbrev MatQ (n : ℕ) := Fin n → Fin n → ℚ

def SymmQ {n : ℕ} (a : MatQ n) : Prop := ∀ i j, a i j = a j i

def form {n : ℕ} (a : MatQ n) (v : Fin n → ℚ) : ℚ :=
  ∑ i : Fin n, ∑ j : Fin n, v i * a i j * v j

def Positive {n : ℕ} (a : MatQ n) : Prop :=
  ∀ v : Fin n → ℚ, v ≠ 0 → 0 < form a v

def LDL {n : ℕ} (a : MatQ n) : Prop :=
  ∃ (L : MatQ n) (D : Fin n → ℚ),
    (∀ i, L i i = 1) ∧ (∀ i j, i < j → L i j = 0) ∧
    (∀ i, 0 < D i) ∧
    ∀ i j, a i j = ∑ k : Fin n, D k * L i k * L j k

/-- Prepending a coordinate with the same ordering as the project's finite grid. -/
def extend {n : ℕ} (x : ℚ) (v : Fin n → ℚ) : Fin (n+1) → ℚ :=
  Fin.cases (motive := fun _ => ℚ) x v

theorem extend_zero {n : ℕ} (x : ℚ) (v : Fin n → ℚ) : extend x v 0 = x := rfl

theorem extend_succ {n : ℕ} (x : ℚ) (v : Fin n → ℚ) (i : Fin n) :
    extend x v i.succ = v i := rfl

/-- If all coordinates of the transposed triangular product vanish, so does v. -/
private theorem lower_inj {n : ℕ} (L : MatQ n)
    (hl : ∀ i, L i i = 1) (hu : ∀ i j, i < j → L i j = 0)
    (v : Fin n → ℚ) (h : ∀ j, (∑ i, v i * L i j) = 0) : v = 0 := by
  induction n with
  | zero => exact funext (fun i => Fin.elim0 i)
  | succ n ih =>
    let T : MatQ n := fun i j => L i.succ j.succ
    let y : Fin n → ℚ := fun i => v i.succ
    have hy : y = 0 := by
      refine ih T (fun i => hl i.succ)
        (fun i j hij => hu i.succ j.succ (Nat.succ_lt_succ hij)) y ?_
      intro j
      have hh := h j.succ
      rw [Fin.sum_univ_succ, hu 0 j.succ (Nat.succ_pos j.val), mul_zero, zero_add] at hh
      exact hh
    have ht (i : Fin n) : v i.succ = 0 := congrFun hy i
    have hz := h 0
    rw [Fin.sum_univ_succ, hl 0, mul_one] at hz
    simp only [ht, zero_mul, Finset.sum_const_zero, add_zero] at hz
    funext j
    cases j using Fin.cases with
    | zero => exact hz
    | succ i => exact ht i

/-- Rectangular versions also apply to restrictions of a larger certificate. -/
theorem form_gram {m n : ℕ} (a : MatQ m) (L : Fin m → Fin n → ℚ) (D : Fin n → ℚ)
    (ha : ∀ i j, a i j = ∑ k : Fin n, D k * L i k * L j k) (v : Fin m → ℚ) :
    form a v = ∑ k, D k * (∑ i, v i * L i k)^2 := by
  let y (k : Fin n) : ℚ := ∑ i, v i * L i k
  calc
    form a v = ∑ i, ∑ k, (v i * L i k) * D k * y k := by
      unfold form
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [y, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ha i j, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    _ = ∑ k, D k * (y k)^2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      change y k * D k * y k = D k * (y k)^2
      ring

theorem positive_of_ldl {n : ℕ} {a : MatQ n} (h : LDL a) : Positive a := by
  obtain ⟨L, D, hl, hu, hd, ha⟩ := h
  intro v hv
  let y (k : Fin n) : ℚ := ∑ i, v i * L i k
  have hy : ∃ k, y k ≠ 0 := by
    by_contra hn
    have hall (j : Fin n) : y j = 0 := by
      by_contra hj
      exact hn ⟨j, hj⟩
    exact hv (lower_inj L hl hu v hall)
  obtain ⟨k, hk⟩ := hy
  rw [form_gram a L D ha v]
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hd i).le (sq_nonneg _))
    ⟨k, Finset.mem_univ _, mul_pos (hd k) (sq_pos_of_ne_zero hk)⟩

end URHConditional.Pivot
