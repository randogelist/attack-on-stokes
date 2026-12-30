import CollatzDeltaOne.Positive.EnergyCos
import CollatzDeltaOne.Positive.LadderScale

/-! A charge that depends on both the phase and the next pair count.
The path recursion and character identity follow Paths and Phase. -/
noncomputable section
namespace CollatzDeltaOne.Positive.Sharp.Energy
open Finset CollatzUniformPrefixBound CollatzUniformPrefixBound.Carry
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1100

private theorem pair_norm_sq (θ : ℝ) :
    ‖(1 : ℂ) + Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)‖^2 =
      (2 * Real.cos θ)^2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_one,
    one_mul, Complex.conj_re, Complex.exp_ofReal_mul_I_re,
    Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, Real.cos_two_mul]
  ring

def coord {h : ℕ} (b : Res h) : ℝ := (b.valMinAbs:ℝ) / 3^(h+1)

theorem centered {h : ℕ} (b : Res h) : |coord b| ≤ 1/2 := by
  have hm := b.valMinAbs_mem_Ioc
  have hl : -((3^(h+1) : ℕ) : ℤ) < b.valMinAbs * 2 := hm.1
  have hu : b.valMinAbs * 2 ≤ ((3^(h+1) : ℕ) : ℤ) := hm.2
  have ha : 2 * |b.valMinAbs| ≤ ((3^(h+1) : ℕ) : ℤ) := by
    rcases le_total 0 b.valMinAbs with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
  have hc : 2 * |(b.valMinAbs:ℝ)| ≤ (3:ℝ)^(h+1) := by exact_mod_cast ha
  rw [coord, abs_div, abs_of_pos (by positivity : 0 < (3:ℝ)^(h+1)),
    div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [hc]

theorem mixed {h : ℕ} (b : Res h) : damp b 1 = Real.cos (Real.pi * coord b) := by
  let θ := Real.pi * coord b
  have hn : 0 ≤ Real.cos θ := by
    have hc := abs_le.mp (centered b)
    unfold θ
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [mul_le_mul_of_nonneg_left hc.1 Real.pi_pos.le],
      by linarith [mul_le_mul_of_nonneg_left hc.2 Real.pi_pos.le]⟩
  have harg : 2 * (Real.pi : ℂ) * Complex.I * b.valMinAbs / (↑(3^(h+1):ℕ):ℂ) =
      ((2 * θ : ℝ) : ℂ) * Complex.I := by
    unfold θ coord
    push_cast
    ring
  have he : ZMod.stdAddChar b = Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := by
    have hcast : ((b.valMinAbs : ℤ) : Res h) = b := ZMod.coe_valMinAbs _
    conv => lhs; rw [← hcast, ZMod.stdAddChar_coe, harg]
  rw [damp, if_pos rfl, he, div_eq_iff (by norm_num : (2:ℝ) ≠ 0), mul_comm _ (2:ℝ)]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) hn)).mp (pair_norm_sq θ)

def tax (x : ℝ) (c : ℕ) : ℝ := 1 + ((3:ℝ)^c*x)^2/20
def pot (x : ℝ) : ℝ := 1+(32/27)*x^2
def charge {h : ℕ} (b : Res h) (c : ℕ) : ℝ :=
  damp b c * (pot (coord b) * tax (coord b) c)

private theorem charge_nonneg {h : ℕ} (b : Res h) (c : ℕ) : 0 ≤ charge b c :=
  mul_nonneg (damp_nonneg _ _) (by unfold pot tax; positivity)

private theorem charge_mean {h : ℕ} (b : Res h) :
    charge b 0 + 2 * charge b 1 + charge b 2 ≤ 4 := by
  have h₀ : damp b 0 = 1 := by simp [damp]
  have h₂ : damp b 2 = 1 := by simp [damp]
  unfold charge tax pot
  rw [h₀,h₂,mixed]
  exact le_trans (le_of_eq (by ring)) (mean_bound (coord b) (centered b))

private def pathSum {h : ℕ} (z : Res h) (t j n : ℕ)
    (A : Res h → ℕ → ℝ) (F : ℕ → ℝ) : ℝ :=
  ∑ w : Word (2*n), (∏ k ∈ range n, A (phaseAt h z t j w k) (pc w k)) * F (wt w)

private theorem pathSum_zero {h : ℕ} (z : Res h) (t j : ℕ)
    (A : Res h → ℕ → ℝ) (F : ℕ → ℝ) :
    pathSum z t j 0 A F = F 0 := by
  simp [pathSum, wt, Word, Fintype.card_fun]

private theorem pathSum_step {h : ℕ} (z : Res h) (t j n : ℕ)
    (A : Res h → ℕ → ℝ) (F : ℕ → ℝ) :
    let b := z * 3^j * 2^(t-2)
    pathSum z t j (n+1) A F =
      A b 0 * pathSum z (t-2) j n A F +
      2 * A b 1 * pathSum z (t-2) (j+1) n A (fun r => F (1+r)) +
      A b 2 * pathSum z (t-2) (j+2) n A (fun r => F (2+r)) := by
  dsimp only
  unfold pathSum
  -- Match the dependent word length in sum_pairs and give its summand explicitly.
  rw [Nat.mul_succ 2 n]
  refine (sum_pairs (2*n) (fun w : Word (2*n+2) =>
    (∏ k ∈ range (n+1), A (phaseAt h z t j w k) (pc w k)) * F (wt w))).trans ?_
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro w _
  simp only [prod_range_succ', phaseAt_zero, pc_head, phaseAt_succ, pc_tail, wt_pairCons,
    Bool.toNat_false, Bool.toNat_true, Nat.zero_add, Nat.add_zero, show (1:ℕ)+1=2 by rfl]
  ring

private theorem charge_total (h : ℕ) (z : Res h) (t j n : ℕ)
     :
    pathSum z t j n charge (fun _ => 1) ≤ 4^n := by
  induction n generalizing t j with
  | zero => simp [pathSum_zero]
  | succ n ih =>
    let b := z * 3^j * 2^(t-2)
    rw [pathSum_step, pow_succ' (4 : ℝ) n]
    refine le_trans (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (ih (t-2) j) (charge_nonneg b 0))
      (mul_le_mul_of_nonneg_left (ih (t-2) (j+1))
        (mul_nonneg (by norm_num) (charge_nonneg b 1))))
      (mul_le_mul_of_nonneg_left (ih (t-2) (j+2)) (charge_nonneg b 2))) ?_
    rw [← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (charge_mean b) (by positivity)

theorem total (h : ℕ) (z : Res h) (t j n : ℕ) :
    (∑ w : Word (2*n), ∏ k ∈ range n, charge (phaseAt h z t j w k) (pc w k)) ≤ 4^n := by
  simpa only [pathSum, mul_one] using charge_total h z t j n
#print axioms total

end CollatzDeltaOne.Positive.Sharp.Energy
end
