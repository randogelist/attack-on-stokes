import CanonicalURH.M149FixedLag.Spine.LagSolve
import CanonicalURH.M149FixedLag.Spine.LagLimit

/-! Restore the scale of (607) and zero-extend the rational normal solution. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace UniversalRHTransfer.FixedLag
open Filter

theorem unscale {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (v p : Fin n → ℝ)
    (c b : ℝ) (hc : 0 < c) (hb : 0 < b) :
    objective (c * b ^ 2) L v p = objective c (b⁻¹ • L) (b⁻¹ • v) p := by
  unfold objective
  rw [Matrix.smul_mulVec, ← smul_add, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul]
  field_simp [hc.ne', hb.ne']
  <;> ring

/-- Recover û_{n,i+1} = I_{i+1}/A₀^(i+1) after dividing w by b. -/
theorem pack_coordinate (a : ℕ → ℤ) (n : ℕ) (ha : 0 < a 0) (i : Fin n) :
    (((pack a n).scale : ℝ)⁻¹ • (pack a n).wreal) i =
      (logInt a (i.val+1) : ℝ) / (a 0 : ℝ) ^ (i.val+1) := by
  have ha' : (0 : ℝ) < (a 0 : ℝ) := by exact_mod_cast ha
  have hp : (a 0 : ℝ)^n = (a 0 : ℝ)^(n-(i.val+1)) * (a 0 : ℝ)^(i.val+1) := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.succ_le_of_lt i.isLt)]
  simp only [Packet.wreal, Pi.smul_apply, smul_eq_mul, pack, Int.cast_mul, Int.cast_pow]
  rw [hp]
  field_simp [ha'.ne']
  <;> ring

namespace Packet
variable {n : ℕ} (d : Packet n)

def original (p : Fin n → ℝ) : ℝ :=
  objective n ((d.scale : ℝ)⁻¹ • d.Treal) ((d.scale : ℝ)⁻¹ • d.wreal) p

theorem cost_scale (hn : 0 < n) (hs : 0 < d.scale) (p : Fin n → ℝ) :
    objective (d.penalty : ℝ) d.Treal d.wreal p = d.original p := by
  unfold original penalty
  push_cast
  exact unscale _ _ _ _ _ (by exact_mod_cast hn) (by exact_mod_cast hs)

theorem minimum607 (hn : 0 < n) (hs : 0 < d.scale) :
    d.cost = d.original d.predictor ∧ ∀ x : Fin n → ℝ, d.cost ≤ d.original x := by
  have hn' : 0 < (n : ℤ) := by exact_mod_cast hn
  have hc : 0 < d.penalty := mul_pos hn' (pow_pos hs 2)
  refine ⟨d.cost_scale hn hs _, fun x => ?_⟩
  rw [← d.cost_scale hn hs x]
  exact (d.normal_min hc).2 x

end Packet

/-- A zero-based coordinate of the rational minimizer, extended by zero. -/
def lagQ (a : ArrayRow) (n k : ℕ) : ℚ :=
  if h : k < n then (pack (a n) n).predictorQ ⟨k,h⟩ else 0

def lags (a : ArrayRow) (n k : ℕ) : ℝ := (lagQ a n k : ℝ)
def remainder (a : ArrayRow) (n : ℕ) : ℝ := (pack (a n) n).residual

theorem lags_zeroExtended (a : ArrayRow) : ZeroExtended (lags a) := by
  intro n k h
  simp [lags, lagQ, not_lt_of_ge h]

theorem lags_at (a : ArrayRow) (n : ℕ) (i : Fin n) :
    lags a n i.val = (pack (a n) n).predictor i := by
  simp [lags, lagQ, i.isLt, Packet.predictor]

theorem energy_eq_lagCost (a : ArrayRow) :
    energy a = lagCost (lags a) (remainder a) := by
  funext n
  let d := pack (a n) n
  have hs : (∑ k ∈ Finset.range n, (lags a n k)^2) =
      dotProduct d.predictor d.predictor := by
    rw [Finset.sum_range]
    unfold dotProduct
    refine Finset.sum_congr rfl ?_
    intro i _
    simp only [lags_at a n i, pow_two, d]
  change dotProduct d.predictor d.predictor + d.residual =
    (∑ k ∈ Finset.range n, (lags a n k)^2) + d.residual
  rw [hs]

theorem energy_zero_iff_lags (a : ArrayRow)
    (hc : RowCauchy (lags a)) (hr : Tendsto (remainder a) atTop (nhds 0)) :
    Tendsto (energy a) atTop (nhds 0) ↔ LagZero (lags a) := by
  rw [energy_eq_lagCost]
  exact lagCost_zero_iff _ _ (tight_of_rowCauchy _ (lags_zeroExtended a) hc) hr

end UniversalRHTransfer.FixedLag
end
