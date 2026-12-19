import OZDI_FIXED_PAIR_RECOVERY.Spine.Euler
import OZDI_FIXED_PAIR_RECOVERY.Spine.Double
import OZDI_FIXED_PAIR_RECOVERY.Spine.Analytic
import OZDI_FIXED_PAIR_RECOVERY.Spine.Even
import OZDI_FIXED_PAIR_RECOVERY.Spine.Exp
import OZDI_FIXED_PAIR_RECOVERY.Spine.Fields

/-! The logarithm of the unit (2π)^z Γ(1-z) on a neighborhood of zero.
The exponential of the sum is identified by the Euler limit. -/

noncomputable section
namespace OZDI.FixedPair
open Filter
open scoped Topology

def logUnit (z : ℂ) : ℂ := linearConstant * z +
  ∑' j : ℕ, (-Complex.log (1 - z / ((j : ℂ) + 1)) - z / ((j : ℂ) + 1))

def unitCoeff (n : ℕ) : ℂ := (if n = 1 then linearConstant else 0) + gen n

theorem unit_analytic : AnalyticAt ℂ logUnit 0 ∧
    ∀ n : ℕ, iteratedDeriv n logUnit 0 = (n.factorial:ℂ) * unitCoeff n := by
  apply series_analytic unitCoeff logUnit
  intro z hz
  have ht : HasSum (fun n : ℕ => if n = 1 then linearConstant * z else (0 : ℂ))
      (linearConstant * z) := hasSum_ite_eq 1 _
  refine (ht.add (log_series z hz)).congr_fun ?_
  intro n
  by_cases hn : n = 1
  · subst n
    simp [unitCoeff, add_mul]
  · simp [unitCoeff, hn]

theorem unit_exp : ∀ᶠ z : ℂ in 𝓝 (0 : ℂ), Complex.exp (logUnit z) =
    (2 * (Real.pi : ℂ)) ^ z * Complex.Gamma (1-z) := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num)] with z hz
  have hn : ‖z‖ < 1 / 2 := by simpa [Metric.mem_ball] using hz
  have hh := tendsto_nhds_unique (log_summable z hn).hasSum.tendsto_sum_nat.cexp
    (gamma_limit z hn)
  have hp : 2 * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hlog : (Real.log (2 * Real.pi) : ℂ) = Complex.log (2 * (Real.pi : ℂ)) := by
    simpa using Complex.ofReal_log (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
  rw [logUnit, Complex.exp_add, hh, Complex.cpow_def_of_ne_zero hp z,
    linearConstant, hlog, add_mul, Complex.exp_add, neg_mul, Complex.exp_neg]
  field_simp [Complex.exp_ne_zero]

def FixesConstants (σ : ℂ ≃+* ℂ) : Prop :=
  σ linearConstant = linearConstant ∧
  ∀ j : ℕ, 0 < j → σ (riemannZeta (2*(j:ℂ)+1)) = riemannZeta (2*(j:ℂ)+1)

theorem unit_stable_iff (σ : ℂ ≃+* ℂ) (hπ : σ theta = theta) :
    Stable σ (fun z => Complex.exp (logUnit z)) ↔ FixesConstants σ := by
  have h0 : logUnit 0 = 0 := by simp [logUnit]
  rw [stable_exp_iff σ logUnit unit_analytic.1 h0]
  have hc : Stable σ logUnit ↔ ∀ n, σ (unitCoeff n) = unitCoeff n := by
    constructor
    · intro h n
      have hh := h.2.2 n
      rw [unit_analytic.2 n, map_mul, map_natCast] at hh
      exact mul_left_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n :
        (n.factorial : ℂ) ≠ 0) hh
    · intro h
      refine ⟨unit_analytic.1, unit_analytic.1, fun n => ?_⟩
      rw [unit_analytic.2 n, map_mul, map_natCast, h]
  rw [hc]
  constructor
  · intro h
    refine ⟨by simpa [unitCoeff, gen] using h 1, ?_⟩
    intro j hj
    have hh := h (2*j+1)
    have hne : 2*j+1 ≠ 1 := by omega
    have hn : ¬ 2*j+1 < 2 := by omega
    simp only [unitCoeff, gen, if_neg hne, if_neg hn, zero_add, map_div₀,
      map_natCast] at hh
    have hp : ((2*j+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2*j)
    have hx := congrArg (fun z : ℂ => z * ((2*j+1 : ℕ) : ℂ)) hh
    simp only [div_mul_cancel₀ _ hp] at hx
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hx
  · rintro ⟨hl,ho⟩ n
    have hz : σ (gen n) = gen n := by
      unfold gen
      split_ifs with hn
      · exact map_zero σ
      rw [map_div₀, map_natCast]
      have hR : σ (riemannZeta (n:ℂ)) = riemannZeta (n:ℂ) := by
        let j := n / 2
        have hj : 0 < j := by dsimp [j]; omega
        rcases (show n = 2*j ∨ n = 2*j+1 by dsimp [j]; omega) with he | he
        · rw [he]; exact even_fixed σ hπ j hj
        · rw [he, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
          exact ho j hj
      rw [hR]
    rw [unitCoeff, map_add, hz]
    split <;> simp [hl]

end OZDI.FixedPair
