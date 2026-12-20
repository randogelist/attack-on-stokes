import Mathlib

namespace FrontierPrime

private theorem harmonic_sum_succ (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.Icc 1 n.succ, f i) =
      (∑ i ∈ Finset.Icc 1 n, f i) + f n.succ := by
  have hI : Finset.Icc 1 n.succ = insert n.succ (Finset.Icc 1 n) := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnot : n.succ ∉ Finset.Icc 1 n := by
    simp only [Finset.mem_Icc]
    omega
  rw [hI, Finset.sum_insert hnot, add_comm]

private theorem harmonic_log_increment {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) ≤ Real.log (x + 1) - Real.log x := by
  have hp : 0 < x + 1 := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hx hp)
  have he : x / (x + 1) - 1 = -(1 / (x + 1)) := by
    field_simp <;> ring
  rw [Real.log_div hx.ne' hp.ne', he] at h
  linarith

/-- In the difference between the two sums the newest summand cancels. -/
private theorem harmonic_real_step {x C S H : ℝ} (hx : 0 < x) (hC : 0 < C)
    (hS : S ≤ C * x) (hH : H - S / x ≤ C * Real.log x) (y : ℝ) :
    H + y / (x + 1) - (S + y) / (x + 1) ≤ C * Real.log (x + 1) := by
  have hp : 0 < x + 1 := by positivity
  have hr : S / x ≤ C := (div_le_iff₀ hx).2 hS
  calc
    H + y / (x + 1) - (S + y) / (x + 1) =
        (H - S / x) + (S / x) / (x + 1) := by
      field_simp <;> ring
    _ ≤ C * Real.log x + C / (x + 1) :=
      add_le_add hH (div_le_div_of_nonneg_right hr hp.le)
    _ = C * Real.log x + C * (1 / (x + 1)) := by ring
    _ ≤ C * Real.log x + C * (Real.log (x + 1) - Real.log x) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (harmonic_log_increment hx) hC.le)
    _ = C * Real.log (x + 1) := by ring

/-- A linear bound on the prefix sums gives a logarithmic harmonic bound. -/
theorem harmonic_of_mean (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hmean : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      (∑ i ∈ Finset.Icc 1 N, w i) ≤ C * (N : ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 1 ≤ N →
      (∑ i ∈ Finset.Icc 1 N, w i / (i : ℝ)) ≤ K * (1 + Real.log (N : ℝ)) := by
  clear hw
  obtain ⟨C, hC, hS⟩ := hmean
  have aux : ∀ N : ℕ, 1 ≤ N →
      (∑ i ∈ Finset.Icc 1 N, w i / (i : ℝ)) -
        (∑ i ∈ Finset.Icc 1 N, w i) / (N : ℝ) ≤ C * Real.log (N : ℝ) := by
    intro N
    induction N with
    | zero => intro h; omega
    | succ n ih =>
      intro _
      by_cases hn : n = 0
      · subst n
        have hI : Finset.Icc (1 : ℕ) 1 = {1} := by
          ext i
          simp only [Finset.mem_Icc, Finset.mem_singleton]
          omega
        simp [hI]
      · have hn1 : 1 ≤ n := by omega
        have hx : 0 < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
        rw [harmonic_sum_succ (fun i => w i / (i : ℝ)) n, harmonic_sum_succ w n]
        simpa only [Nat.cast_succ] using
          harmonic_real_step hx hC (hS n) (ih hn1) (w n.succ)
  refine ⟨C, hC, ?_⟩
  intro N hN
  have hx : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hp : (∑ i ∈ Finset.Icc 1 N, w i) / (N : ℝ) ≤ C :=
    (div_le_iff₀ hx).2 (hS N)
  linarith only [aux N hN, hp]

end FrontierPrime
