import FRONTIER_PRIME.Spine.Exceptional

/-! Strict real cutoffs. The statement includes summability to exclude the
default value of a nonsummable real tsum. -/
noncomputable section
namespace FrontierPrime
open Filter Asymptotics
open scoped Classical

def rootTail (x : ℝ) : ℝ :=
  ∑' r : ℕ, if x < (r : ℝ) ∧ exceptional r then 1 / (r : ℝ) else 0

def RealTailStatement : Prop :=
  Summable recMass ∧
  rootTail =O[atTop] (fun x : ℝ => Real.log (Real.log x) / Real.log x)

private theorem compare_floor {x : ℝ} (hx : 0 ≤ x)
    (hn : 1 ≤ ⌊x⌋₊) (hl : 4 ≤ Real.log (⌊x⌋₊ : ℝ)) :
    Real.log (Real.log (⌊x⌋₊ : ℝ)) / Real.log (⌊x⌋₊ : ℝ) ≤
      2 * (Real.log (Real.log x) / Real.log x) := by
  have hn1 : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hn
  have hp : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by linarith
  have hlp : 0 < Real.log (⌊x⌋₊ : ℝ) := by linarith
  have hh := Real.log_le_log hp (Nat.floor_le hx)
  have hpx := hlp.trans_le hh
  have hlog : Real.log x ≤ 2 * Real.log (⌊x⌋₊ : ℝ) := by
    have hu : x ≤ 2 * (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
    have h := Real.log_le_log (hp.trans_le (Nat.floor_le hx)) hu
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hp.ne'] at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hu := Real.log_le_log hlp hh
  have hnn : 0 ≤ Real.log (Real.log x) := Real.log_nonneg (by linarith)
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ hlp hpx).mpr
  calc
    _ ≤ Real.log (Real.log x) * Real.log x := mul_le_mul_of_nonneg_right hu hpx.le
    _ ≤ Real.log (Real.log x) * (2 * Real.log (⌊x⌋₊ : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog hnn
    _ = _ := by ring

theorem real_tail_of_nat (h : ExceptionalStatement) : RealTailStatement := by
  obtain ⟨hs,C,hC,N,hN⟩ := h
  obtain ⟨B,hB⟩ := large_log
  refine ⟨hs, Asymptotics.isBigO_iff.mpr ⟨C * 2, ?_⟩⟩
  filter_upwards [eventually_ge_atTop ((max N B : ℕ) : ℝ)] with x hx
  have hx0 : 0 ≤ x := (Nat.cast_nonneg _).trans hx
  have hfloor : max N B ≤ ⌊x⌋₊ := Nat.le_floor hx
  obtain ⟨hn,hl⟩ := hB ⌊x⌋₊ ((le_max_right _ _).trans hfloor)
  have hf : rootTail x =
      ∑' r : ℕ, if ⌊x⌋₊ < r ∧ exceptional r then 1 / (r : ℝ) else 0 := by
    unfold rootTail
    simp only [Nat.floor_lt hx0]
  have ht : 0 ≤ rootTail x := by
    unfold rootTail
    apply tsum_nonneg
    intro r
    split <;> positivity
  rw [Real.norm_of_nonneg ht, Real.norm_eq_abs, hf]
  refine (hN ⌊x⌋₊ ((le_max_left _ _).trans hfloor)).trans ?_
  refine (mul_le_mul_of_nonneg_left (compare_floor hx0 hn hl) hC.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)

end FrontierPrime
end
