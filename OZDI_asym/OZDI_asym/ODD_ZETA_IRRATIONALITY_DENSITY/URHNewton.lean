import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
The normalized rising factorial is the Newton basis for a negative binomial
series. Absolute convergence on the positive real interval controls the
whole half-plane to its left by local uniform comparison.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

def basis (z : ℂ) (k : ℕ) : ℂ := Ring.choose (z + k - 1) k

private theorem choose_step {K : Type*} [Field K] [CharZero K] (z : K) (k : ℕ) :
    Ring.choose (z + ((k + 1 : ℕ) : K) - 1) (k + 1) =
      Ring.choose (z + k - 1) k * (z + k) / ((k : K) + 1) := by
  have h := Ring.choose_add_smul_choose (z + k - 1) k 1
  simp only [Nat.choose_one_right, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
    sub_add_cancel, Ring.choose_one_right] at h
  have hn : (k : K) + 1 ≠ 0 := by
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rw [Nat.cast_add, Nat.cast_one, ← add_assoc, add_sub_cancel_right,
    eq_div_iff hn, mul_comm _ ((k : K) + 1), h, mul_comm]

theorem basis_succ (z : ℂ) (k : ℕ) :
    basis z (k + 1) = basis z k * (z + k) / (k + 1 : ℂ) :=
  choose_step z k

theorem basis_zero (z : ℂ) : basis z 0 = 1 :=
  Ring.choose_zero_right _

theorem basis_diff (k : ℕ) : Differentiable ℂ (fun z => basis z k) := by
  induction k with
  | zero =>
    simp only [basis_zero]
    exact differentiable_const _
  | succ k ih =>
    simp only [basis_succ]
    exact (ih.mul (differentiable_id.add (differentiable_const (k : ℂ)))).div_const _

theorem basis_pos {x : ℝ} (hx : 0 < x) (k : ℕ) :
    0 < Ring.choose (x + k - 1) k := by
  induction k with
  | zero => rw [Ring.choose_zero_right]; exact zero_lt_one
  | succ k ih =>
    rw [choose_step]
    exact div_pos (mul_pos ih (add_pos_of_pos_of_nonneg hx (Nat.cast_nonneg _)))
      (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)

theorem basis_ofReal (x : ℝ) (k : ℕ) :
    basis (x : ℂ) k = ((Ring.choose (x + k - 1) k : ℝ) : ℂ) := by
  simp only [basis, Complex.ofReal_choose, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_one, Complex.ofReal_natCast]

/-- Bound a finite initial segment by one multiple of the positive real basis. -/
private theorem finite_majorant (z : ℂ) {x : ℝ} (hx : 0 < x) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧
      ∀ k ≤ N, ∀ w ∈ U, ‖basis w k‖ ≤ C * ‖basis (x : ℂ) k‖ := by
  induction N with
  | zero =>
    refine ⟨1, zero_le_one, Set.univ, isOpen_univ, Set.mem_univ _, ?_⟩
    intro k hk w _
    have he : k = 0 := Nat.eq_zero_of_le_zero hk
    simp [he, basis_zero]
  | succ n ih =>
    obtain ⟨C, hC, U, hU, hz, hbound⟩ := ih
    have hB : 0 < ‖basis (x : ℂ) (n + 1)‖ := by
      rw [basis_ofReal, Complex.norm_of_nonneg (basis_pos hx _).le]
      exact basis_pos hx _
    let D := (‖basis z (n + 1)‖ + 1) / ‖basis (x : ℂ) (n + 1)‖
    let V := {w : ℂ | ‖basis w (n + 1)‖ < ‖basis z (n + 1)‖ + 1}
    have hV : IsOpen V :=
      isOpen_lt (basis_diff (n + 1)).continuous.norm continuous_const
    have hzV : z ∈ V := lt_add_of_pos_right ‖basis z (n+1)‖ (show (0:ℝ) < 1 from zero_lt_one)
    refine ⟨max C D, hC.trans (le_max_left _ _), U ∩ V, hU.inter hV, ⟨hz, hzV⟩, ?_⟩
    intro k hk w hw
    rcases eq_or_lt_of_le hk with rfl | hk'
    · have hlt : ‖basis w (n + 1)‖ < ‖basis z (n + 1)‖ + 1 := hw.2
      exact hlt.le.trans ((div_le_iff₀ hB).mp (le_max_right C D))
    · exact (hbound k (Nat.le_of_lt_succ hk') w hw.1).trans
        (mul_le_mul_of_nonneg_right (le_max_left C D) (norm_nonneg _))

/-- A sufficiently far translate places the point strictly inside the disk
centered at `-N` whose rightmost point is `x`. -/
private theorem exists_shift {z : ℂ} {x : ℝ} (hx : 0 < x) (hz : z.re < x) :
    ∃ N : ℕ, ‖z + (N : ℂ)‖ < x + N := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((‖z‖ ^ 2 - x ^ 2) / (2 * (x - z.re)))
  have h := (div_lt_iff₀ (by linarith : 0 < 2 * (x - z.re))).mp hN
  refine ⟨N, (sq_lt_sq₀ (norm_nonneg _) (add_nonneg hx.le (Nat.cast_nonneg _))).mp ?_⟩
  rw [Complex.sq_norm, Complex.normSq_apply] at h ⊢
  simp only [Complex.add_re, Complex.add_im, Complex.natCast_re, Complex.natCast_im,
    add_zero]
  nlinarith only [h]

private theorem shift_le {w : ℂ} {x : ℝ} {N k : ℕ}
    (h : ‖w + (N : ℂ)‖ < x + N) (hk : N ≤ k) :
    ‖w + (k : ℂ)‖ ≤ x + k := by
  induction k, hk using Nat.le_induction with
  | base => exact h.le
  | succ k _ ih =>
    simp only [Nat.cast_succ, ← add_assoc]
    exact (norm_add_le (w + (k : ℂ)) 1).trans (add_le_add ih norm_one.le)

/-- Above the shift the same constant works for every term, by the recurrence. -/
private theorem basis_majorant (z : ℂ) {x : ℝ} (hx : 0 < x) (hz : z.re < x) :
    ∃ C : ℝ, ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧
      ∀ k : ℕ, ∀ w ∈ U, ‖basis w k‖ ≤ C * ‖basis (x : ℂ) k‖ := by
  obtain ⟨N, hN⟩ := exists_shift hx hz
  obtain ⟨C, hC, U, hU, hzU, hb⟩ := finite_majorant z hx N
  let V := {w : ℂ | ‖w + (N : ℂ)‖ < x + N}
  have hV : IsOpen V := by
    have hc : Continuous (fun w : ℂ => w + (N : ℂ)) := continuous_id.add continuous_const
    exact isOpen_lt hc.norm continuous_const
  refine ⟨C, U ∩ V, hU.inter hV, ⟨hzU, hN⟩, ?_⟩
  intro k w hw
  rcases le_total k N with hk | hk
  · exact hb k hk w hw.1
  induction k, hk using Nat.le_induction with
  | base => exact hb N le_rfl w hw.1
  | succ k hk ih =>
    have hrad : ‖w + (k : ℂ)‖ ≤ x + k := shift_le hw.2 hk
    have hr : ‖(x : ℂ) + (k : ℂ)‖ = x + k := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_add,
        Complex.norm_of_nonneg (add_nonneg hx.le (Nat.cast_nonneg _))]
    rw [basis_succ, basis_succ, norm_div, norm_div, norm_mul, norm_mul, hr,
      ← mul_div_assoc, ← mul_assoc C]
    exact div_le_div_of_nonneg_right
      (mul_le_mul ih hrad (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))) (norm_nonneg _)

/-- Absolute convergence on the real interval `(0,a)` gives holomorphy on `Re z < a`. -/
theorem newton_diff (c : ℕ → ℂ) {a : ℝ} (ha : 0 < a)
    (h : ∀ x : ℝ, 0 < x → x < a → Summable (fun k => ‖basis (x : ℂ) k * c k‖)) :
    DifferentiableOn ℂ (fun z => ∑' k, basis z k * c k) {z : ℂ | z.re < a} := by
  intro z hz
  change z.re < a at hz
  obtain ⟨x, hzx, hxa⟩ := exists_between (max_lt ha hz)
  obtain ⟨hx, hzx'⟩ := max_lt_iff.mp hzx
  obtain ⟨C, U, hU, hzU, hb⟩ := basis_majorant z hx hzx'
  have hf (k : ℕ) : DifferentiableOn ℂ (fun w => basis w k * c k) U :=
    ((basis_diff k).mul_const (c k)).differentiableOn
  have hle (k : ℕ) (w : ℂ) (hw : w ∈ U) :
      ‖basis w k * c k‖ ≤ C * ‖basis (x : ℂ) k * c k‖ := by
    rw [norm_mul, norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb k w hw) (norm_nonneg _)
  have hd := Complex.differentiableOn_tsum_of_summable_norm
    (F := fun k w => basis w k * c k) ((h x hx hxa).mul_left C) hf hU hle
  exact (hd.differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt

end Secondgen.Admission.OddURH
