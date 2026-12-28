import Ramanujanse.T3Liouville.Spine.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two balls use squared norms. The weighted estimate is expressed
with arbitrary nonnegative majorants, so no unbounded real supremum is used. -/
noncomputable section
set_option autoImplicit false
namespace T3Liouville

structure System (X I : Type) where
  phase : ℕ → X → Prop
  read : X → I → ℝ
  field : ℕ → X → I → ℝ
  energy : ℕ → X → ℝ
  diss : ℕ → X → ℝ

namespace System
variable {X I : Type} (D : System X I)

def ball0 (n : ℕ) (R : ℝ) (x : X) : Prop :=
  D.phase n x ∧ D.energy n x ≤ R ^ 2

def ball1 (n : ℕ) (R : ℝ) (x : X) : Prop :=
  D.phase n x ∧ D.diss n x ≤ R ^ 2

def rate (ν : ℝ) (n : ℕ) (x : X) : ℝ := (D.diss n x) ^ 2 / ν ^ 3

theorem rate_nonneg {ν : ℝ} (hν : 0 < ν) (n : ℕ) (x : X) :
    0 ≤ D.rate ν n x :=
  div_nonneg (sq_nonneg _) (pow_nonneg hν.le 3)

def L (n : ℕ) (p : Poly I) (x : X) : ℝ :=
  p.diff (D.read x) (D.field n x)

theorem L_add (n : ℕ) (p r : Poly I) (x : X) :
    D.L n (.add p r) x = D.L n p x + D.L n r x := rfl

theorem L_scale (n : ℕ) (p : Poly I) (c : ℝ) (x : X) :
    D.L n (p.scale c) x = c * D.L n p x := Poly.diff_scale _ _ _ _

def Controls (ν : ℝ) (n : ℕ) (R : ℝ) (p : Poly I) (B : ℝ) : Prop :=
  ∀ y, D.ball0 n R y → |D.L n p y| ≤ B * D.rate ν n y

def Estimate (ν : ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (p : Poly I), 4 ≤ p.order →
      ∀ B : ℝ, 0 ≤ B → D.Controls ν n R p B →
        ∀ x, D.ball1 n R x → |p.eval (D.read x)| ≤ C * B

def UnitTest (ν : ℝ) (n : ℕ) (R : ℝ) (p : Poly I) : Prop :=
  4 ≤ p.order ∧ ∀ y, D.ball0 n R y → |D.L n p y| ≤ D.rate ν n y

def BoundAt (ν : ℝ) (n : ℕ) (R : ℝ) (x : X) (C : ℝ) : Prop :=
  ∀ p : Poly I, D.UnitTest ν n R p → |p.eval (D.read x)| ≤ C

def UnitEstimate (ν : ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 ≤ C ∧
    ∀ n x, D.ball1 n R x → D.BoundAt ν n R x C

theorem unit_of_estimate {ν : ℝ} (h : D.Estimate ν) : D.UnitEstimate ν := by
  intro R hR
  obtain ⟨C, hC, hbound⟩ := h R hR
  refine ⟨C, hC, ?_⟩
  intro n x hx p hp
  have hc : D.Controls ν n R p 1 := by
    intro y hy
    rw [one_mul]
    exact hp.2 y hy
  simpa only [mul_one] using hbound n p hp.1 1 zero_le_one hc x hx

theorem bound_rescale {ν R C B : ℝ} {n : ℕ} {x : X} {p : Poly I}
    (hu : D.BoundAt ν n R x C) (hp : 4 ≤ p.order)
    (hB : 0 < B) (hb : D.Controls ν n R p B) :
    |p.eval (D.read x)| ≤ C * B := by
  have hu' : D.UnitTest ν n R (p.scale B⁻¹) := by
    refine ⟨by simpa only [Poly.order_scale] using hp, ?_⟩
    intro y hy
    rw [D.L_scale, abs_mul, abs_of_pos (inv_pos.mpr hB)]
    exact (mul_le_mul_of_nonneg_left (hb y hy) (inv_pos.mpr hB).le).trans_eq
      (inv_mul_cancel_left₀ hB.ne' _)
  have he := hu _ hu'
  rw [Poly.eval_scale, abs_mul, abs_of_pos (inv_pos.mpr hB)] at he
  apply (div_le_iff₀ hB).mp
  rw [div_eq_mul_inv, mul_comm _ (B⁻¹)]
  exact he

/-- Positive perturbation also covers a zero majorant. -/
theorem estimate_iff_unit {ν : ℝ} (hν : 0 < ν) :
    D.Estimate ν ↔ D.UnitEstimate ν := by
  refine ⟨D.unit_of_estimate, ?_⟩
  intro h R hR
  obtain ⟨C, hC, hu⟩ := h R hR
  refine ⟨C, hC, ?_⟩
  intro n p hp B hB hb x hx
  apply le_of_not_gt
  intro hbad
  let δ := (|p.eval (D.read x)| - C * B) / (C + 1)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hbad) (by linarith)
  have he : δ * (C + 1) = |p.eval (D.read x)| - C * B :=
    div_mul_cancel₀ _ (by linarith : C + 1 ≠ 0)
  have hinc : D.Controls ν n R p (B + δ) := by
    intro y hy
    exact (hb y hy).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hδ.le) (D.rate_nonneg hν n y))
  have hle := D.bound_rescale (hu n x hx) hp (add_pos_of_nonneg_of_pos hB hδ) hinc
  linarith only [hle, he, hδ]

end System
end T3Liouville
end
