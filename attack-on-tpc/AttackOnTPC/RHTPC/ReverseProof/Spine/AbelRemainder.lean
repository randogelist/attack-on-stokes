import AttackOnTPC.RHTPC.ReverseProof.Spine.PowerError
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.NumberTheory.LSeries.Deriv

/-! # Normal convergence for the one-step Abel remainder -/

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace AttackOnTPC.RHTPC

def abelError (b : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, b n * powerError n s

theorem poly_summable {b : ℕ → ℂ} {k : ℕ} {C : ℝ} {s : ℂ}
    (hb : ∀ n : ℕ, 1 ≤ n → ‖b n‖ ≤ C*(n:ℝ)^k) (hs : (k:ℝ)+1 < s.re) :
    LSeriesSummable b s := by
  refine LSeriesSummable_of_le_const_mul_rpow hs ⟨C,fun n hn => ?_⟩
  rw [add_sub_cancel_right, Real.rpow_natCast]
  exact hb n (by omega)

private theorem abel_majorant {b : ℕ → ℂ} {k : ℕ} {C σ R : ℝ}
    (h0 : b 0 = 0) (hC : 0 ≤ C)
    (hb : ∀ n : ℕ, 1 ≤ n → ‖b n‖ ≤ C*(n:ℝ)^k)
    (hσ : 0 < σ) (hR : 0 < R)
    {w : ℂ} (hw : σ < w.re) (hwR : ‖w‖ < R) (n : ℕ) :
    ‖b n * powerError n w‖ ≤ (C * (R * (R+1))) * (n:ℝ)^((k:ℝ) - (σ+2)) := by
  by_cases hn : n = 0
  · rw [hn,h0,zero_mul,norm_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
  have hn1 : 1 ≤ n := by omega
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn1
  have hwp : ‖w+1‖ ≤ R+1 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    linarith only [hwR]
  have he : ‖powerError n w‖ ≤ R * (R+1) * (n:ℝ)^(-(σ+2)) := by
    refine (powerError_bound hn1 (hσ.trans hw)).trans ?_
    exact mul_le_mul (mul_le_mul hwR.le hwp (norm_nonneg _) hR.le)
      (Real.rpow_le_rpow_of_exponent_le hn' (by linarith only [hw]))
      (Real.rpow_nonneg (by positivity) _) (by positivity)
  rw [norm_mul]
  refine (mul_le_mul (hb n hn1) he (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [sub_eq_add_neg, Real.rpow_add (zero_lt_one.trans_le hn'), Real.rpow_natCast]
  ring

theorem abel_properties {b : ℕ → ℂ} {k : ℕ} {C : ℝ}
    (h0 : b 0 = 0) (hC : 0 ≤ C)
    (hb : ∀ n : ℕ, 1 ≤ n → ‖b n‖ ≤ C*(n:ℝ)^k)
    {s : ℂ} (hs : 0 < s.re) (hk : (k:ℝ) < s.re+1) :
    Summable (fun n : ℕ => b n * powerError n s) ∧ AnalyticAt ℂ (abelError b) s := by
  obtain ⟨σ,hlo,hi⟩ := exists_between (max_lt hs (show (k:ℝ)-1 < s.re by linarith))
  have hσ := (le_max_left _ _).trans_lt hlo
  have hσ' := (le_max_right _ _).trans_lt hlo
  let R := ‖s‖ + 1
  have hR : 0 < R := by unfold R; positivity
  have hsR : ‖s‖ < R := by unfold R; linarith
  let V := {w : ℂ | σ < w.re} ∩ {w : ℂ | ‖w‖ < R}
  have ho : IsOpen V := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)
  have hmem : s ∈ V := ⟨hi,hsR⟩
  have ht : Summable (fun n : ℕ => (n:ℝ)^((k:ℝ) - (σ+2))) :=
    Real.summable_nat_rpow.mpr (by linarith only [hσ'])
  have hu := ht.mul_left (C * (R * (R+1)))
  refine ⟨Summable.of_norm_bounded hu (abel_majorant h0 hC hb hσ hR hi hsR), ?_⟩
  let F : ℕ → ℂ → ℂ := fun n w => b n * powerError n w
  have hd : ∀ n : ℕ, DifferentiableOn ℂ (F n) V := by
    intro n
    by_cases hn : n = 0
    · subst n
      simp only [F,h0,zero_mul]
      exact differentiableOn_const _
    · intro w _
      exact ((powerError_analytic (by omega : 1 ≤ n) w).differentiableAt.const_mul
        (b n)).differentiableWithinAt
  have hs' := Complex.differentiableOn_tsum_of_summable_norm hu hd ho
    (fun n w hw => abel_majorant h0 hC hb hσ hR hw.1 hw.2 n)
  exact hs'.analyticOnNhd ho s hmem

end AttackOnTPC.RHTPC
