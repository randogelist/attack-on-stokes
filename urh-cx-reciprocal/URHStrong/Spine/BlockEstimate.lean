import URHStrong.Spine.Charges
import URHStrong.Spine.BlockBound
import URHStrong.Spine.Budget

/-! Block estimates use the same moment form as the full-grid proof.
The split at 7/10 leaves the pole charge at most 1/160. -/
set_option autoImplicit false
noncomputable section
namespace URHStrong.Moments
open Finset
open URHConditional (Code)

variable {m h : ℕ}

private def blockMass (mode : Bool) (h : ℕ) (v : Fin m → ℚ) : ℝ :=
  7/20 * V v * S v / (gain mode h : ℝ)

private theorem blockMass_nn (mode : Bool) (h : ℕ) (v : Fin m → ℚ) :
    0 ≤ blockMass mode h v := by
  have hg := BlockProof.gain_real_pos mode h
  have hs := S_nn v
  have hv := V_nn v
  unfold blockMass
  positivity

private theorem B_block (mode : Bool) (v : Fin m → ℚ) (hh : h ≤ m)
    (hv : Block mode h v) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) (1/2)) :
    |B v u| ≤ blockMass mode h v := by
  have hg := BlockProof.gain_real_pos mode h
  have hn := V_nn v
  have hsqrt : 33/10 ≤ Real.sqrt 11 := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 11)]
    norm_num
  refine (B_small v u (231 / 200 * V v / (gain mode h : ℝ)) (by positivity)
    (fun x hx => block_eval mode v hh hv (u*x) (on_half hu hx))).trans ?_
  apply (div_le_iff₀ (by positivity : 0 < Real.sqrt 11)).mpr
  calc
    _ = blockMass mode h v * (33/10) := by unfold blockMass; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsqrt (blockMass_nn mode h v)

private theorem block_pole (mode : Bool) (v : Fin m → ℚ) (hh : h ≤ m)
    (hv : Block mode h v) :
    |pole v| ≤ W v + blockMass mode h v / 160 := by
  have hlo (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) (7/10)) :
      |B v (t^2)| ≤ blockMass mode h v := by
    apply B_block mode v hh hv
    refine ⟨sq_nonneg _, ?_⟩
    exact (pow_le_pow_left₀ ht.1 ht.2 2).trans (by norm_num)
  refine (pole_bound v (7/10) _ (by norm_num) (by norm_num) hlo).trans ?_
  norm_num
  <;> linarith only [W_nn v, blockMass_nn mode h v]

private theorem charge_mul (c : Code) (m : ℕ) (M : ℝ) :
    (charge c m : ℝ) * M = (c.pole:ℝ) * (M/160) +
      ∑ r ∈ Icc 2 m, (digitSize c m r : ℝ) * (M/(r:ℝ)^6) := by
  unfold charge
  push_cast
  rw [add_mul, Finset.sum_mul]
  congr 1
  · ring
  · exact sum_congr rfl fun _ _ => by ring

theorem block_raw (c : Code) (v : Fin m → ℚ) (h : ℕ) (mode : Bool)
    (hm : 1 ≤ m) (ok : Eligible c m h mode) (hv : Block mode h v) :
    -(V v ^ 2 / (8 * (m:ℝ)^2)) ≤ F v (raw c m) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hz : (m:ℝ) * (charge c m : ℝ) ≤ 2 * (gain mode h : ℝ) := by
    have hreal := (Rat.cast_le (K := ℝ)).mpr ok.2.2
    push_cast at hreal
    exact hreal
  have budget := block_budget m c.bias c.pole (charge c m : ℝ) (gain mode h : ℝ)
    (S v) (V v) hm' ok.2.1 (BlockProof.gain_real_pos mode h) (S_nn v) (V_nn v) hz
  have estimate := raw_lower v c (W v + blockMass mode h v / 160)
    (fun r => blockMass mode h v / (r:ℝ)^6) (block_pole mode v ok.1 hv)
    (fun r hr => div_le_div_of_nonneg_right
      (B_block mode v ok.1 hv (reciprocal_half r (mem_Icc.mp hr).1)) (by positivity))
  refine budget.trans (le_trans (le_of_eq ?_) estimate)
  change (c.bias:ℝ) * (S v ^ 2 / 2) - (c.pole:ℝ) * S v ^ 2 -
    (charge c m : ℝ) * blockMass mode h v = _
  rw [S_sq, charge_mul]
  ring

end URHStrong.Moments
end
