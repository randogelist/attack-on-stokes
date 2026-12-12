import KTheta6N.Spine.KTFamily
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! BX31 and BX32. Interpolation and rank-one expansion on the original pencil. -/
namespace KThetaAnchor.Transport
open KTheta.Family
noncomputable section

def M (n : ℕ) (x : ℚ) : Matrix (Fin (6*n)) (Fin (6*n)) ℚ :=
  (pencil n).map (Polynomial.eval x)

theorem M_apply (n : ℕ) (x : ℚ) (i j : Fin (6*n)) :
    M n x i j = x * slope n i j + intercept n i j := by
  simp [M, pencil, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  exact mul_comm _ _

theorem symmetric (n : ℕ) (x : ℚ) (i j : Fin (6*n)) :
    M n x i j = M n x j i := by
  rw [M_apply, M_apply]
  simp only [slope, intercept, Nat.add_comm i.val j.val]

theorem interpolate {l u c d : ℚ} (h : l < u) (hc : 0 < c) (hd : 0 < d)
    (a b e x : ℚ) :
    x * a + b = e +
      c * (x-l) * ((u*a+b-e) / (c * (u-l))) +
      d * (u-x) * ((l*a+b-e) / (d * (u-l))) := by
  have huv : u-l ≠ 0 := (sub_pos.mpr h).ne'
  have hc' := hc.ne'
  have hd' := hd.ne'
  field_simp <;> ring

/-- Apply once per entry of the positive diagonal certificate in §32. -/
theorem positive_factors_iff {l u c d : ℚ} (h : l < u) (hc : 0 < c) (hd : 0 < d)
    (a b : ℚ) :
    (0 < l*a+b ∧ 0 < u*a+b) ↔
      ∃ s t : ℚ, 0 < s ∧ 0 < t ∧
        ∀ x : ℚ, x*a+b = c*(x-l)*s + d*(u-x)*t := by
  have hu := sub_pos.mpr h
  constructor
  · rintro ⟨hl, hr⟩
    refine ⟨(u*a+b)/(c*(u-l)), (l*a+b)/(d*(u-l)),
      div_pos hr (mul_pos hc hu), div_pos hl (mul_pos hd hu), ?_⟩
    intro x
    simpa only [sub_zero, zero_add] using interpolate h hc hd a b 0 x
  · rintro ⟨s,t,hs,ht,he⟩
    constructor
    · rw [he l, sub_self, mul_zero, zero_mul, zero_add]
      exact mul_pos (mul_pos hd hu) ht
    · rw [he u, sub_self, mul_zero, zero_mul, add_zero]
      exact mul_pos (mul_pos hc hu) hs

variable {I J : Type} [Fintype I]

def form (A : Matrix I I ℚ) (v : I → ℚ) : ℚ :=
  ∑ b, (∑ a, v a * A a b) * v b

def rankOne (v : I → ℚ) (w : J → ℚ) : Matrix I J ℚ :=
  fun i j => v i * w j

theorem pull_rankOne (A : Matrix I I ℚ) (v : I → ℚ) (w : J → ℚ) (i j : J) :
    ((rankOne v w).transpose * A * rankOne v w) i j =
      form A v * (w i * w j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rankOne, form]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro b _
  refine Finset.sum_congr rfl ?_
  intro a _
  ring

theorem pull_sum {k : ℕ} (A : Matrix I I ℚ) (v : I → ℚ)
    (w : Fin k → J → ℚ) (i j : J) :
    (∑ r, ((rankOne v (w r)).transpose * A * rankOne v (w r)) i j) =
      form A v * ∑ r, w r i * w r j := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun r _ => pull_rankOne A v (w r) i j)

/-- The two groups of columns factor the endpoint matrices of §31. -/
structure Data (m n k t : ℕ) where
  l : ℚ
  u : ℚ
  c : ℚ
  d : ℚ
  ε : ℚ
  ord : l < u
  hc : 0 < c
  hd : 0 < d
  slack : 0 < ε
  v : Fin (6*m) → ℚ
  w : Fin (6*m) → ℚ
  left : ∀ x : ℚ, form (M m x) v = c * (x-l)
  right : ∀ x : ℚ, form (M m x) w = d * (u-x)
  S : Fin k → Fin (6*n) → ℚ
  T : Fin t → Fin (6*n) → ℚ
  upper : ∀ i j, (∑ r, S r i * S r j) =
    (M n u i j - (if i = j then ε else 0)) / (c * (u-l))
  lower : ∀ i j, (∑ r, T r i * T r j) =
    (M n l i j - (if i = j then ε else 0)) / (d * (u-l))

/-- Equation (62), including the exact rank-one matrices. -/
theorem BX31 {m n k t : ℕ} (D : Data m n k t) (x : ℚ) (i j : Fin (6*n)) :
    M n x i j = (if i = j then D.ε else 0) +
      (∑ r, ((rankOne D.v (D.S r)).transpose * M m x * rankOne D.v (D.S r)) i j) +
      (∑ r, ((rankOne D.w (D.T r)).transpose * M m x * rankOne D.w (D.T r)) i j) := by
  rw [pull_sum, pull_sum, D.left, D.right, D.upper, D.lower]
  simp only [M_apply]
  exact interpolate D.ord D.hc D.hd _ _ _ _

theorem in_bounds {m n k t : ℕ} (D : Data m n k t) {x : ℚ}
    (hv : 0 ≤ form (M m x) D.v) (hw : 0 ≤ form (M m x) D.w) :
    D.l ≤ x ∧ x ≤ D.u := by
  rw [D.left] at hv
  rw [D.right] at hw
  constructor
  · exact le_of_not_gt (fun h => (not_lt_of_ge hv) (mul_neg_of_pos_of_neg D.hc (sub_neg.mpr h)))
  · exact le_of_not_gt (fun h => (not_lt_of_ge hw) (mul_neg_of_pos_of_neg D.hd (sub_neg.mpr h)))

/-- Carry the middle summand unchanged in the two-order transfer. -/
theorem paired_step {U V W : Type} {k : ℕ}
    (P : U → ℝ) (Q : V → ℝ) (R : W → ℝ) (E : U → ℝ)
    (A : Fin k → U → W) (h : ∀ x, P x = E x + ∑ i, R (A i x))
    (p : U × V) :
    P p.1 + Q p.2 = E p.1 + Q p.2 + ∑ i, R (A i p.1) := by
  rw [h p.1]
  ring

end
end KThetaAnchor.Transport
