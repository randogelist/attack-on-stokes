import URHStrong.Spine.Analytics

/-! Quadratic forms for finite interpolation. Eliminating the first
coordinate uses the real Schur complement. A zero pivot forces a zero row. -/

set_option autoImplicit false
noncomputable section
namespace URHStrong.PickProof
open Finset

variable {n : ℕ}

def ps (A : Fin n → Fin n → ℝ) : Prop :=
  ∀ v : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, v i * A i j * v j

theorem ps_diag {A : Fin n → Fin n → ℝ} (h : ps A) (i : Fin n) : 0 ≤ A i i := by
  have t := h (fun j => if i = j then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at t
  simpa [ite_mul] using t

theorem ps_scale {A : Fin n → Fin n → ℝ} (h : ps A) (c : Fin n → ℝ)
    (q : ℝ) (hq : 0 ≤ q) :
    ps (fun i j => q * c i * A i j * c j) := by
  intro v
  refine (mul_nonneg hq (h (fun i => c i * v i))).trans_eq ?_
  simp only [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private def L (A : Fin (n+1) → Fin (n+1) → ℝ) (v : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, A 0 j.succ * v j

private def Q (A : Fin (n+1) → Fin (n+1) → ℝ) (v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, v i * A i.succ j.succ * v j

private theorem ps_split {A : Fin (n+1) → Fin (n+1) → ℝ} (h : ps A)
    (sym : ∀ i j, A i j = A j i) (t : ℝ) (v : Fin n → ℝ) :
    0 ≤ A 0 0 * t^2 + 2 * t * L A v + Q A v := by
  have row : (∑ j : Fin n, t * A 0 j.succ * v j) = t * L A v := by
    unfold L
    rw [Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have col : (∑ i, v i * A i.succ 0 * t) = t * L A v := by
    unfold L
    rw [Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sym i.succ 0]
    ring
  have hp := h (Fin.cons (α := fun _ => ℝ) t v)
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_add_distrib] at hp
  rw [row, col] at hp
  unfold Q
  linarith only [hp]

theorem ps_zero_row {A : Fin (n+1) → Fin (n+1) → ℝ} (h : ps A)
    (sym : ∀ i j, A i j = A j i) (he : A 0 0 = 0) (i : Fin (n+1)) :
    A 0 i = 0 := by
  cases i using Fin.cases with
  | zero => exact he
  | succ j =>
    let v : Fin n → ℝ := fun k => if j = k then 1 else 0
    have hl : L A v = A 0 j.succ := by simp [L, v, mul_ite]
    by_contra hn
    have hne : L A v ≠ 0 := by rw [hl]; exact hn
    let t := -(Q A v + 1)/(2 * L A v)
    have hq := ps_split h sym t v
    have ht : 2 * t * L A v = -(Q A v + 1) := by
      unfold t
      field_simp <;> ring
    rw [he, ht] at hq
    linarith only [hq]

theorem ps_schur {A : Fin (n+1) → Fin (n+1) → ℝ} (h : ps A)
    (sym : ∀ i j, A i j = A j i) (ha : A 0 0 ≠ 0) :
    ps (fun i j : Fin n => A i.succ j.succ - A 0 i.succ * A 0 j.succ / A 0 0) := by
  intro v
  have hp := ps_split h sym (-(L A v) / A 0 0) v
  have hq : 0 ≤ Q A v - (A 0 0)⁻¹ * (L A v)^2 := by
    refine hp.trans_eq ?_
    field_simp <;> ring
  refine hq.trans_eq ?_
  unfold Q L
  rw [sq, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

end URHStrong.PickProof
end
