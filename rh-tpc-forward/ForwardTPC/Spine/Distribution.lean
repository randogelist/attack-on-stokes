import AttackOnTPC.RHTPC.Spine.RowLimit

/-!
# Distribution at the fixed residue −2

The classical input is a consequence of Bombieri–Vinogradov with log
saving exponent 2. For every sufficiently large X the level X^(2/5)
lies below X^(1/2) / (log X)^B for any fixed B. The odd moduli are
exactly those for which −2 is a reduced residue. We use only this
residue and the endpoint X in the estimate.
-/

set_option autoImplicit false
noncomputable section
open Filter

namespace AttackOnTPC.RHTPC

/-- Sum of absolute errors for ψ(X; q, −2), with q ≤ X^(2/5). -/
def fixedResidueError (X : ℕ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 X).filter (fun q => q^5 ≤ X^2 ∧ Odd q),
    |psiRow X q - (X : ℝ) / (Nat.totient q : ℝ)|

/-- The fixed-residue estimate is an explicit hypothesis. -/
def FixedResidueBV : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    fixedResidueError X ≤ C * (X : ℝ) / (Real.log X)^2

theorem cubePsiError_le_fixedResidueError {k : ℕ} (hk : 1 ≤ k) :
    cubePsiError k ≤ fixedResidueError (k^3) := by
  unfold cubePsiError fixedResidueError
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
  intro q hq
  obtain ⟨hqk, ho⟩ := Finset.mem_filter.mp hq
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hqk
  have hk3 : k ≤ k^3 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hk (by decide : 1 ≤ (3 : ℕ)))
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl, hu.trans hk3⟩, ?_, ho⟩
  rw [← pow_mul]
  exact (Nat.pow_le_pow_left hu 5).trans (pow_le_pow_right₀ hk (by decide))

theorem cubeBV_of_fixedResidueBV (h : FixedResidueBV) : CubeBV := by
  obtain ⟨C, hC, hbound⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.1 hbound
  intro ε he
  have hlog : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (1 : ℕ),
    hlog.eventually (eventually_ge_atTop (C / ε))] with k hkN hk hratio
  change C / ε ≤ Real.log k at hratio
  have hk3 : k ≤ k^3 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hk (by decide : 1 ≤ (3 : ℕ)))
  have hle : Real.log k ≤ Real.log ((k^3 : ℕ) : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr hk) (Nat.cast_le.mpr hk3)
  have hpos : 0 < Real.log k := (div_pos hC he).trans_le hratio
  have hscale : C ≤ ε * Real.log ((k^3 : ℕ) : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ he).mp (hratio.trans hle)
  have hb := (cubePsiError_le_fixedResidueError hk).trans (hN (k^3) (hkN.trans hk3))
  refine (mul_le_mul_of_nonneg_left hb hpos.le).trans ?_
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (pow_pos (hpos.trans_le hle) 2)).mpr
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul hle hscale hC.le (hpos.le.trans hle))
    (Nat.cast_nonneg (α := ℝ) (k^3))).trans_eq ?_
  ring

end AttackOnTPC.RHTPC
