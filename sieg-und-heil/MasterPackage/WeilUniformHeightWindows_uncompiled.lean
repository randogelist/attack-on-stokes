import MasterPackage.WeilWindowScalarCertificate_uncompiled
import MasterPackage.WeilQuantitativeHeightV41_uncompiled
import MasterPackage.AffineLocalPowerAbsorption_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.WeilUniformHeightWindows_uncompiled

open WeilCertifiedTailV40
open WeilQuantitativeHeightV41
open WeilWindowScalarCertificate_uncompiled
open AffineLocalPowerAbsorption_uncompiled
open AttackOnTPC.WeilKernel
open AttackOnTPC.FixedAnchor
open AttackOnTPC.TraceReceiver
open AttackOnTPC.UniversalShiftedEdge

/-! UNCOMPILED. An explicit uniform polynomial-height receiver for the
V40 lower enclosure. V41 supplies the logarithmic tail budget under the
explicit zero-count bound. The radius is approximately 1/(2n); the
readout amplification is bounded by 18 N sqrt N for 2 <= n < N.
No effective zero enumeration or numerical certification is asserted. -/

theorem log_succ_increment_bounds (x : ℝ) (hx : 0 < x) :
    1 / (x + 1) ≤ Real.log (x + 1) - Real.log x ∧
      Real.log (x + 1) - Real.log x ≤ 1 / x := by
  have hxp : 0 < x + 1 := by linarith
  have hdiv : 0 < (x + 1) / x := div_pos hxp hx
  have h1 := Real.one_sub_inv_le_log_of_pos hdiv
  have h2 := Real.log_le_sub_one_of_pos hdiv
  rw [Real.log_div hxp.ne' hx.ne'] at h1 h2
  have he1 : 1 - ((x + 1) / x)⁻¹ = 1 / (x + 1) := by
    field_simp [hx.ne', hxp.ne'] <;> ring
  have he2 : (x + 1) / x - 1 = 1 / x := by
    field_simp [hx.ne'] <;> ring
  rw [he1] at h1
  rw [he2] at h2
  exact ⟨h1, h2⟩

theorem isolationRadius_reciprocal_bounds (n : ℕ) (hn : 2 ≤ n) :
    1 / (2 * ((n : ℝ) + 1)) ≤ isolationRadius n ∧
      isolationRadius n ≤ 1 := by
  have hn1 : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn0 : 0 < (n : ℝ) := by linarith
  have hleft := log_succ_increment_bounds ((n : ℝ) - 1) (by linarith)
  rw [show (n : ℝ) - 1 + 1 = (n : ℝ) by ring] at hleft
  have hright := log_succ_increment_bounds (n : ℝ) hn0
  have hden : 0 < (n : ℝ) + 1 := by linarith
  have hinv : 1 / ((n : ℝ) + 1) ≤ 1 / (n : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hn0 (by linarith)
  have hnsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  unfold isolationRadius frequency
  rw [hnsub, Nat.cast_add, Nat.cast_one]
  constructor
  · have hm := le_min (hinv.trans hleft.1) hright.1
    have he : 1 / (2 * ((n : ℝ) + 1)) =
        (1 / ((n : ℝ) + 1)) / 2 := by ring
    rw [he]
    exact div_le_div_of_nonneg_right hm (by norm_num)
  · have hm := (min_le_right (Real.log (n : ℝ) - Real.log ((n : ℝ) - 1))
        (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ))).trans hright.2
    have hInv : 1 / (n : ℝ) ≤ 1 :=
      (div_le_iff₀ hn0).mpr (by linarith)
    linarith only [hm, hInv]

theorem ratioTailFactor_formula (n : ℕ) (hn : 2 ≤ n) :
    ratioTailFactor n = Real.sqrt (n : ℝ) / Real.log (n : ℝ) *
      (isolationRadius n + 4 / isolationRadius n) := by
  have hr := radius_pos hn
  have hl : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  unfold ratioTailFactor readoutScale envelope
  field_simp [Real.pi_ne_zero, hr.ne', hl.ne'] <;> ring

/-- Uniform amplification envelope with a deliberately conservative
constant. It uses neither the zero-count law nor a prime assumption. -/
theorem RATIO_TAIL_FACTOR_UNIFORM_BOUND (N n : ℕ)
    (hn : 2 ≤ n) (hnN : n + 1 ≤ N) :
    ratioTailFactor n ≤ 18 * (N : ℝ) * Real.sqrt (N : ℝ) := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hNR : (n : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hnN
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h
    exact h
  have hl : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
    hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hl0 : 0 < Real.log (n : ℝ) := by linarith
  have hs := Real.sqrt_le_sqrt (show (n : ℝ) ≤ (N : ℝ) by linarith)
  have hs0 : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
  have hscale : Real.sqrt (n : ℝ) / Real.log (n : ℝ) ≤
      2 * Real.sqrt (N : ℝ) := by
    apply (div_le_iff₀ hl0).mpr
    have h := mul_le_mul_of_nonneg_left hl
      (show 0 ≤ 2 * Real.sqrt (N : ℝ) by positivity)
    linarith only [hs, h]
  obtain ⟨hrlo, hrhi⟩ := isolationRadius_reciprocal_bounds n hn
  have hr := radius_pos hn
  have hRec : 4 / isolationRadius n ≤ 8 * ((n : ℝ) + 1) := by
    have h := (div_le_iff₀ (show 0 < 2 * ((n : ℝ) + 1) by positivity)).mp hrlo
    apply (div_le_iff₀ hr).mpr
    nlinarith only [h]
  have hBracket : isolationRadius n + 4 / isolationRadius n ≤ 9 * (N : ℝ) := by
    linarith only [hrhi, hRec, hNR, hN1]
  rw [ratioTailFactor_formula n hn]
  calc
    _ ≤ (2 * Real.sqrt (N : ℝ)) * (9 * (N : ℝ)) :=
      mul_le_mul hscale hBracket (by positivity) (by positivity)
    _ = _ := by ring

def quadraticWindowHeight (Y : ℕ) : ℕ := (Y + 3) ^ 2

/-- A common quadratic zero-height cutoff makes every start and every
second coordinate accurate. The threshold may depend on the supplied
zero-count constant; it is not an explicit evaluated numerical cutoff. -/
theorem QUADRATIC_HEIGHT_EVENTUALLY_UNIFORM_ACCURACY
    (hS : ZeroKernelSummable) (C : ℝ) (hC : 0 ≤ C)
    (hCount : ExplicitZeroCountBound C) :
    ∃ K : ℕ, ∀ Y : ℕ, K ≤ Y →
      UniformWindowAccuracy (logarithmicTailBudget C) (quadraticWindowHeight Y) Y := by
  obtain ⟨J, hJ⟩ := scaled_log_power_le_power (360 * C) 1
    (1 / 2) (1 / 8) (by positivity) (by norm_num) (by norm_num)
  refine ⟨J, ?_⟩
  intro Y hY n hn hnY
  let N := Y + 3
  have hN2 : 2 ≤ N := by dsimp [N]; omega
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hJN : J ≤ N := by dsimp [N]; omega
  have hnN : n + 1 ≤ N := by dsimp [N]; omega
  have hf := RATIO_TAIL_FACTOR_UNIFORM_BOUND N n hn hnN
  let M := quadraticWindowHeight Y
  have hM : 0 < M := by dsimp [M, quadraticWindowHeight]; positivity
  have hB0 : 0 ≤ logarithmicTailBudget C M :=
    (zeroTail_nonneg M).trans (LOGARITHMIC_TAIL_BUDGET_SOUND hS C hCount M)
  have hlogN : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN2)
  have hlog : Real.log (8 * ((N : ℝ) ^ 2)) ≤ 5 * Real.log (N : ℝ) := by
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ hN0.ne'), Real.log_pow,
      show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
    norm_num <;> linarith only [hlogN]
  have hB : logarithmicTailBudget C M ≤
      (4 * C * (5 * Real.log (N : ℝ))) / (N : ℝ) ^ 2 := by
    unfold logarithmicTailBudget
    rw [if_neg hM.ne']
    have hcast : (M : ℝ) = (N : ℝ) ^ 2 := by simp [M, quadraticWindowHeight, N]
    rw [hcast]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog (by positivity)) (sq_nonneg _)
  have hsmall := hJ N hJN
  rw [pow_one, ← Real.sqrt_eq_rpow] at hsmall
  have hsmall' : 720 * C * Real.log (N : ℝ) ≤ Real.sqrt (N : ℝ) / 8 := by
    linarith only [hsmall]
  have hmul := mul_le_mul_of_nonneg_right hf (show 0 ≤ 2 * logarithmicTailBudget C M by positivity)
  have hBound : 2 * ratioTailFactor n * logarithmicTailBudget C M ≤
      (36 * (N : ℝ) * Real.sqrt (N : ℝ)) *
        ((4 * C * (5 * Real.log (N : ℝ))) / (N : ℝ) ^ 2) := by
    calc
      _ ≤ (36 * (N : ℝ) * Real.sqrt (N : ℝ)) * logarithmicTailBudget C M := by
        nlinarith only [hmul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hB (by positivity)
  calc
    _ ≤ (36 * (N : ℝ) * Real.sqrt (N : ℝ)) *
        ((4 * C * (5 * Real.log (N : ℝ))) / (N : ℝ) ^ 2) := hBound
    _ = (720 * C * Real.log (N : ℝ)) *
        ((N : ℝ) * Real.sqrt (N : ℝ) / (N : ℝ) ^ 2) := by ring
    _ ≤ (Real.sqrt (N : ℝ) / 8) *
        ((N : ℝ) * Real.sqrt (N : ℝ) / (N : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hsmall' (by positivity)
    _ = 1 / 8 := by
      have hs := Real.sq_sqrt hN0.le
      field_simp [hN0.ne'] <;> nlinarith only [congrArg (fun z : ℝ => (N : ℝ) * z) hs]

end MasterPackage.WeilUniformHeightWindows_uncompiled
