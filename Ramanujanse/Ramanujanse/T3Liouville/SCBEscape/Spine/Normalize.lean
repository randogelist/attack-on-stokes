import Ramanujanse.T3Liouville.Spine.Operator
import Mathlib

/-! A purely polynomial consequence of diverging unit-test evaluations.
The same sequence is valid eventually on every fixed positive radius. -/
noncomputable section
set_option autoImplicit false
open Filter

namespace T3Liouville.System

variable {X I : Type} (D : System X I) {ν R : ℝ}

theorem unit_on_smaller_ball {n : ℕ} {S : ℝ} {p : Poly I}
    (hp : D.UnitTest ν n R p) (hS : 0 ≤ S) (hle : S ≤ R) :
    D.UnitTest ν n S p := by
  refine ⟨hp.1, ?_⟩
  intro y hy
  exact hp.2 y ⟨hy.1, hy.2.trans (pow_le_pow_left₀ hS hle 2)⟩

theorem eventually_unit_of_expanding (hR : 0 < R) (p : ℕ → Poly I)
    (hp : ∀ n, D.UnitTest ν n (R + (n : ℝ)) (p n)) (S : ℝ) (hS : 0 < S) :
    ∀ᶠ n : ℕ in atTop, D.UnitTest ν n S (p n) := by
  obtain ⟨m, hm⟩ := exists_nat_gt S
  filter_upwards [eventually_ge_atTop m] with n hn
  have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact D.unit_on_smaller_ball (hp n) hS.le
    (hm.le.trans (hmn.trans (le_add_of_nonneg_left hR.le)))

/-- Normalize by the signed evaluation. The chosen sequence is independent
of both the radius and the requested tolerance. -/
theorem normalize_escaping (hν : 0 < ν) (x : ℕ → X) (p : ℕ → Poly I)
    (hord : ∀ n, 4 ≤ (p n).order)
    (hp : ∀ S : ℝ, 0 < S → ∀ᶠ n : ℕ in atTop, D.UnitTest ν n S (p n))
    (hv : Tendsto (fun n => (p n).eval (D.read (x n))) atTop atTop) :
    ∃ w : ℕ → Poly I, (∀ n, 4 ≤ (w n).order) ∧
      (∀ᶠ n : ℕ in atTop, (w n).eval (D.read (x n)) = 1) ∧
      ∀ S : ℝ, 0 < S → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n : ℕ in atTop, D.Controls ν n S (w n) ε := by
  let v : ℕ → ℝ := fun n => (p n).eval (D.read (x n))
  change Tendsto v atTop atTop at hv
  refine ⟨fun n => (p n).scale (v n)⁻¹, ?_, ?_, ?_⟩
  · intro n
    simpa only [Poly.order_scale] using hord n
  · filter_upwards [hv.eventually_gt_atTop 0] with n hn
    rw [Poly.eval_scale]
    exact inv_mul_cancel₀ hn.ne'
  · intro S hS ε hε
    filter_upwards [hp S hS, hv.eventually_gt_atTop (1 / ε)] with n hn hb
    have hpos : 0 < v n := (one_div_pos.mpr hε).trans hb
    have hsmall : (v n)⁻¹ ≤ ε := calc
      (v n)⁻¹ = 1 / v n := (one_div _).symm
      _ ≤ ε := (div_le_iff₀ hpos).mpr
        (((div_lt_iff₀ hε).mp hb).le.trans_eq (mul_comm (v n) ε))
    intro y hy
    rw [D.L_scale, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
    exact (mul_le_mul_of_nonneg_left (hn.2 y hy) (inv_pos.mpr hpos).le).trans
      (mul_le_mul_of_nonneg_right hsmall (D.rate_nonneg hν n y))

/-- A direct contradiction with the proposed estimate at one radius. -/
theorem not_estimate_of_normalized {x : ℕ → X} {w : ℕ → Poly I}
    (hR : 0 < R) (hx : ∀ n, D.ball1 n R (x n))
    (ho : ∀ n, 4 ≤ (w n).order)
    (hv : ∀ᶠ n : ℕ in atTop, (w n).eval (D.read (x n)) = 1)
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, D.Controls ν n R (w n) ε) :
    ¬ D.Estimate ν := by
  intro he
  obtain ⟨C, hC, hb⟩ := he R hR
  have hpos : 0 < C + 1 := add_pos_of_nonneg_of_pos hC one_pos
  have hε : 0 < 1 / (C + 1) := one_div_pos.mpr hpos
  obtain ⟨n, hn, hctrl⟩ := (hv.and (hc (1 / (C + 1)) hε)).exists
  have hbad := hb n (w n) (ho n) (1 / (C + 1)) hε.le hctrl (x n) (hx n)
  rw [hn, abs_one] at hbad
  have hlt : C * (1 / (C + 1)) < 1 := calc
    C * (1 / (C + 1)) = C / (C + 1) := by rw [← mul_div_assoc, mul_one]
    _ < 1 := (div_lt_one hpos).mpr (lt_add_one C)
  exact (not_le_of_gt hlt) hbad

end T3Liouville.System
end
