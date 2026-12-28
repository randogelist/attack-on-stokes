import Ramanujanse.T3Liouville.Converse.Spine.Bound
import Ramanujanse.T3Liouville.Converse.Spine.Discount
import Ramanujanse.T3Liouville.Converse.Spine.Occupation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Equations (1) and (19b) from the B-Tier note. Physical cutoff N = n+1.
These polynomials are unrestricted. The original CX unit tests are unchanged. -/
noncomputable section
set_option autoImplicit false
open Set Filter SingularClosure MethbokeAddon.EhrenfestObstruction
open MethbokeAddon.WeakFouriermanB AttackOnStokes.XRegular
open scoped Topology

namespace T3Liouville.Converse

def level (n : ℕ) (y : FourierCoeff) : ℝ := 1 + halfEnstrophy (n+1) y

def production (ν : ℝ) (n : ℕ) (y : FourierCoeff) : ℝ :=
  (coefficientEnstrophyRate ν (n+1) y / 2) / level n y ^ 2

def Certificate (ν c p δ R : ℝ) (n : ℕ) (P : Poly Axis) : Prop :=
    ∀ y, (native ν).ball0 n R y →
      level n y ^ p * slowGate δ (production ν n y) <
        discount n * weight52 (level n y) * P.eval (readAxis y) -
          (native ν).L n P y - c * level n y * production ν n y * P.eval (readAxis y)

def pass (ν c p : ℝ) (R m n : ℕ) : Prop :=
  ∃ (x : FourierCoeff) (P : Poly Axis), phase n x ∧
    coefficientDissipation (n+1) x < (R : ℝ)^2 ∧ P.eval (readAxis x) < 1 ∧
    Certificate ν c p (1 / (m : ℝ)) (R : ℝ) n P

def StaticTest (ν c p : ℝ) : Prop :=
  ∃ R m : ℕ, 0 < R ∧ 0 < m ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ pass ν c p R m n

def A (ν p : ℝ) : Prop := StaticTest ν 0 p
def B (ν c : ℝ) : Prop := StaticTest ν c 1
def Lift (ν : ℝ) : Prop := B ν 0 → B ν (3 / 2)

theorem one_le_level (n : ℕ) (y : FourierCoeff) : 1 ≤ level n y :=
  le_add_of_nonneg_right (halfEnstrophy_nonneg _ _)

theorem A_mono {ν p q : ℝ} (hpq : p ≤ q) (ha : A ν q) : A ν p := by
  obtain ⟨R, m, hR, hm, h⟩ := ha
  refine ⟨R, m, hR, hm, fun N => ?_⟩
  obtain ⟨n, hn, x, P, hx, hi, he, hu⟩ := h N
  refine ⟨n, hn, x, P, hx, hi, he, fun y hy => ?_⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (one_le_level n y) hpq)
    (show 0 ≤ slowGate (1 / (m : ℝ)) (production ν n y) from le_max_left _ _)) (hu y hy)

/-- Algebra behind the conjugation. No claim that a nonintegral power
times a polynomial is itself polynomial. -/
theorem conjugate {g F c q dq lam w : ℝ} (hg : 0 < g) :
    lam * w * (g ^ c * q) -
      ((F * g ^ 2 * c * g ^ (c - 1)) * q + g ^ c * dq) =
        g ^ c * (lam * w * q - dq - c * g * F * q) := by
  rw [Real.rpow_sub_one hg.ne']
  field_simp
  <;> ring

theorem production_cap {D d C : ℝ} (hD : 0 ≤ D) (hC : 0 ≤ C)
    (h : d ≤ C * D ^ 3) : (d / 2) / (1 + D / 2) ^ 2 ≤ 2 * C * D := by
  apply (div_le_iff₀ (by positivity : 0 < (1 + D / 2) ^ 2)).mpr
  have hh : D ^ 2 ≤ 4 * (1 + D / 2) ^ 2 := by nlinarith
  have hb := mul_le_mul_of_nonneg_left hh (mul_nonneg hC hD)
  linarith only [h, hb]

/-- Every gap left by the gate can be paid from the kinetic energy. -/
theorem gate_energy {ν δ C D F : ℝ} (hν : 0 < ν) (hδ : 0 < δ)
    (hC : 0 < C) (hD : 0 ≤ D) (hf : F ≤ 2 * (C / ν ^ 3) * D) :
    1 ≤ slowGate δ F + C / (ν ^ 4 * δ) * (2 * ν * D) := by
  have hpos : 0 ≤ C / (ν ^ 4 * δ) * (2 * ν * D) := by positivity
  rcases le_or_gt F δ with hlow | hhigh
  · rw [slowGate_one hδ hlow]
    exact le_add_of_nonneg_right hpos
  · have heq : C / (ν ^ 4 * δ) * (2 * ν * D) = (2 * (C / ν ^ 3) * D) / δ := by
      field_simp
      <;> ring
    rw [heq]
    have hlarge : 1 ≤ (2 * (C / ν ^ 3) * D) / δ :=
      (le_div_iff₀ hδ).mpr (by rw [one_mul]; exact hhigh.le.trans hf)
    exact hlarge.trans (le_add_of_nonneg_left (slowGate_nonneg δ F))

end T3Liouville.Converse
end
