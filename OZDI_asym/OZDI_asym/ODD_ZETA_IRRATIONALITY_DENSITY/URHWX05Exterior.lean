import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Glue

/-!
# WX-05. Separate the Euler bound from the elementary factors

The absolute mass at 2 controls the entire log Euler contribution on
the closed exterior half-plane. Only the prefactor enters Outer.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open Filter TheEndOfRH
open scoped Topology

theorem PrimeData.mass_bound (D : PrimeData) {s : ℂ} (hs : 2 ≤ s.re) (q : ℕ) :
    ‖D.logTerm q s‖ ≤ D.mass q := by
  by_cases hp : IsPrimePow q
  · have hq : (1 : ℝ) ≤ q := by
      exact_mod_cast (show 1 ≤ q from Nat.pos_of_ne_zero hp.ne_zero)
    rw [mass, D.log_norm hp, D.log_norm hp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg hq)
    simpa using neg_le_neg hs
  · simp [mass, logTerm, hp]

namespace RightData

variable {H : StripLFamily} {m : H.Object} (B : RightData H m) {ω : ℂ} {k : ℕ}

def total : ℝ := ∑' q, B.arithmetic.data.mass q

theorem total_nonneg : 0 ≤ B.total :=
  tsum_nonneg fun _ => norm_nonneg _

theorem log_bound {s z : ℂ} (hs : 2 ≤ s.re)
    (hz : HasSum (fun q => B.arithmetic.data.logTerm q s) z) : z.re ≤ B.total := by
  refine (Complex.re_le_norm z).trans ?_
  apply le_of_tendsto hz.tendsto_sum_nat.norm
  filter_upwards with n
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (fun q _ => B.arithmetic.data.mass_bound hs q)).trans
      (B.arithmetic.mass_summable.sum_le_tsum (Finset.range n) (fun _ _ => norm_nonneg _)))

def prefactor (s : ℂ) : ℂ :=
  B.F s * (B.arithmetic.data.pole.eval s / B.den s)

/-- This estimate involves no Euler coefficients and no continued values. -/
def Outer (k : ℕ) : Prop :=
  ∀ s : ℂ, 2 ≤ s.re →
    ‖B.prefactor s‖ ≤ Real.exp (k * s.re * Real.log ‖s + 2‖)

theorem euler_bound {s : ℂ} (hs : 2 ≤ s.re) :
    ‖B.glue ω s‖ ≤ Real.exp B.total * ‖B.prefactor s‖ := by
  have hp : 0 < s.re := by linarith
  obtain ⟨z, hz, he⟩ := B.arithmetic.euler s (by linarith)
  have heq : B.glue ω s = Complex.exp z * B.prefactor s := by
    rw [B.glue_right hp, B.right_eq hp (B.den_ne hp (by linarith)), raw, he, prefactor]
    simp only [div_eq_mul_inv]
    ring
  rw [heq, norm_mul, Complex.norm_exp]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (B.log_bound hs hz)) (norm_nonneg _)

theorem exterior (h : B.Outer k) {s : ℂ} (hs : 2 ≤ s.re) :
    ‖B.glue ω s‖ ≤ Real.exp (B.total + k * s.re * Real.log ‖s + 2‖) := by
  rw [Real.exp_add]
  exact (B.euler_bound hs).trans
    (mul_le_mul_of_nonneg_left (h s hs) (Real.exp_pos _).le)

theorem edge (h : B.Outer k) {s : ℂ} (hs : s.re = 2) :
    ‖B.glue ω s‖ ≤ Real.exp B.total * ‖s + 2‖ ^ (2*k) := by
  have hp : 0 < ‖s + 2‖ := by
    have hr := Complex.re_le_norm (s + 2)
    norm_num [hs] at hr
    linarith
  refine (B.exterior h hs.ge).trans_eq ?_
  rw [Real.exp_add, hs, mul_comm (k : ℝ) 2,
    show (2 : ℝ) * k = ↑(2*k : ℕ) by simp,
    Real.exp_nat_mul, Real.exp_log hp]

end RightData

end Secondgen.Admission.OddURH.WX05

end
