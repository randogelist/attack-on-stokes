import HLChan.Signed599.Spine.Threshold
import HLChan.Signed599.Spine.Index
import HLChan.Signed599.Spine.Labels
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The gap between the deletion exponent and the signed threshold. -/

set_option autoImplicit false
noncomputable section
open Filter

namespace MasterPackage.HardyLittlewood.Signed599

def rho (i : ℕ) : ℝ :=
  (labelRhoNum i (order i) : ℝ) / labelRhoDen i (order i)

theorem rho_nonneg (i : ℕ) : 0 ≤ rho i :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Clearing the two denominators leaves the positive integer i + 1. -/
theorem rho_lt_nu (i : ℕ) : rho i < nu i := by
  have hgap : labelRhoNum i (order i) * (i + 1) + (i + 1) =
      labelRhoDen i (order i) := by
    unfold labelRhoNum labelRhoDen labelEtaDen
    ring
  have hn : labelRhoNum i (order i) * (i + 1) < labelRhoDen i (order i) := by
    rw [← hgap]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos i)
  have hd : 0 < (labelRhoDen i (order i) : ℝ) := by
    unfold labelRhoDen labelEtaDen
    positivity
  have hs : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
  rw [rho, nu, div_lt_div_iff₀ hd (by positivity : 0 < (i : ℝ) + 1), one_mul, ← hs]
  exact_mod_cast hn

def Cost (F : ℕ → ℕ → ℚ) : Prop :=
  ∀ i : ℕ, 0 < i → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ N : ℕ in atTop, |(F i N : ℝ)| ≤ C * (lengthX i N : ℝ) ^ (rho i + ε)

/-- Spend half the exponent gap on the estimate and half on its constant. -/
theorem cost_small {F : ℕ → ℕ → ℚ} (h : Cost F) (i : ℕ) (hi : 0 < i)
    (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, |(F i N : ℝ)| ≤ δ * (lengthX i N : ℝ) ^ nu i := by
  let ε := (nu i - rho i) / 2
  have he : 0 < ε := half_pos (sub_pos.mpr (rho_lt_nu i))
  have hsum : ε + (rho i + ε) = nu i := by
    unfold ε
    ring
  obtain ⟨C, _, hC⟩ := h i hi ε he
  have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  filter_upwards [hC, eventually_ge_atTop (1 : ℕ), ht.eventually_ge_atTop (C / δ)]
    with N hF hN hlarge
  have hx : 0 < (lengthX i N : ℝ) := by exact_mod_cast lengthX_pos i N
  have hNX : (N : ℝ) ≤ (lengthX i N : ℝ) := by exact_mod_cast lengthX_ge hi hN
  have hscale : C ≤ δ * (lengthX i N : ℝ) ^ ε := by
    rw [mul_comm δ]
    exact (div_le_iff₀ hd).mp
      (hlarge.trans (Real.rpow_le_rpow (Nat.cast_nonneg N) hNX he.le))
  refine hF.trans ((mul_le_mul_of_nonneg_right hscale
    (Real.rpow_nonneg hx.le (rho i + ε))).trans_eq ?_)
  rw [mul_assoc, ← Real.rpow_add hx, hsum]

end MasterPackage.HardyLittlewood.Signed599
end
