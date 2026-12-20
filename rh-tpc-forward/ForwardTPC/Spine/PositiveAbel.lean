import AttackOnTPC.RHTPC.Spine.LogWeight

/-!
# Positivity under inverse-log weighting

The two summation-by-parts remainders start at zero at index 2.
Convexity and monotonicity of the inverse-log weights preserve both signs.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnTPC.RHTPC

namespace PositiveAbel

def primitive (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 2 n, f j

def tri (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 2 n, ((n : ℝ) + 1 - (j : ℝ)) * f j

def w (n : ℕ) : ℝ := (Real.log n)⁻¹

private def dropW (n : ℕ) : ℝ := w n - w (n+1)

private def firstRem (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  primitive (fun j => f j * w j) n - w n * primitive f n -
    dropW n * (tri f n - primitive f n)

private def secondRem (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  tri (fun j => f j * w j) n - w n * tri f n

private theorem sum_step (f : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    (∑ j ∈ Finset.Icc 2 (n+1), f j) = (∑ j ∈ Finset.Icc 2 n, f j) + f (n+1) := by
  have he : Finset.Icc 2 (n+1) = insert (n+1) (Finset.Icc 2 n) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [he, Finset.sum_insert (by simp), add_comm]

private theorem primitive_step (f : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    primitive f (n+1) = primitive f n + f (n+1) :=
  sum_step f hn

theorem tri_step (f : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    tri f (n+1) = tri f n + primitive f (n+1) := by
  unfold tri
  rw [sum_step _ hn, primitive_step f hn, ← add_assoc]
  unfold primitive
  rw [← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  · ring

private theorem inv_log_convex {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hbc : b ≤ c) (hd : c-b ≤ b-a) : b⁻¹ - c⁻¹ ≤ a⁻¹ - b⁻¹ := by
  have hb := ha.trans_le hab
  have hc := hb.trans_le hbc
  calc
    _ = (c-b) * (b⁻¹*c⁻¹) := by field_simp
    _ ≤ (b-a) * (a⁻¹*b⁻¹) := by
      have hprod : b⁻¹*c⁻¹ ≤ a⁻¹*b⁻¹ :=
        mul_le_mul (inv_anti₀ ha hab) (inv_anti₀ hb hbc)
          (inv_nonneg.mpr hc.le) (inv_nonneg.mpr ha.le)
      exact mul_le_mul hd hprod (by positivity) (sub_nonneg.mpr hab)
    _ = _ := by field_simp

private theorem drop_bounds {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ dropW n ∧ dropW (n+1) ≤ dropW n := by
  have ha : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hab : Real.log n ≤ Real.log (n+1 : ℕ) :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (Nat.le_succ n))
  have hbc : Real.log (n+1 : ℕ) ≤ Real.log (n+1+1 : ℕ) :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (Nat.le_succ (n+1)))
  exact ⟨sub_nonneg.mpr (inv_anti₀ ha hab),
    inv_log_convex ha hab hbc ((logWeight_step (n := n+1) (by omega)).2.trans
      (logWeight_step (n := n) (by omega)).1)⟩

private theorem first_step (f : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    firstRem f (n+1) = firstRem f n + (dropW n - dropW (n+1)) * tri f n := by
  unfold firstRem
  rw [tri_step f hn, primitive_step (fun j => f j * w j) hn, primitive_step f hn]
  unfold dropW
  ring

private theorem second_step (f : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    secondRem f (n+1) = secondRem f n + firstRem f n + 2 * dropW n * tri f n := by
  unfold secondRem firstRem
  rw [tri_step (fun j => f j * w j) hn, tri_step f hn,
    primitive_step (fun j => f j * w j) hn, primitive_step f hn]
  unfold dropW
  ring

private theorem rem_nonneg (f : ℕ → ℝ) (hf : ∀ n : ℕ, 2 ≤ n → 0 ≤ tri f n)
    (n : ℕ) (hn : 2 ≤ n) : 0 ≤ firstRem f n ∧ 0 ≤ secondRem f n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have htwo : Finset.Icc 2 (2 : ℕ) = {2} := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_singleton]
      omega
    have hzero : firstRem f 2 = 0 ∧ secondRem f 2 = 0 := by
      constructor <;> simp only [firstRem, secondRem, tri, primitive, htwo,
        Finset.sum_singleton] <;> ring
    exact ⟨hzero.1.ge, hzero.2.ge⟩
  | succ n hn ih =>
    obtain ⟨hd, hmono⟩ := drop_bounds hn
    rw [first_step f hn, second_step f hn]
    exact ⟨add_nonneg ih.1 (mul_nonneg (sub_nonneg.mpr hmono) (hf n hn)),
      add_nonneg (add_nonneg ih.2 ih.1) (mul_nonneg (mul_nonneg (by norm_num) hd) (hf n hn))⟩

end PositiveAbel

open PositiveAbel in
theorem positiveAbel (f : ℕ → ℝ)
    (hf : ∀ n : ℕ, 2 ≤ n →
      0 ≤ ∑ j ∈ Finset.Icc 2 n, ((n : ℝ) + 1 - (j : ℝ)) * f j)
    (n : ℕ) (hn : 2 ≤ n) :
    0 ≤ ∑ j ∈ Finset.Icc 2 n, ((n : ℝ) + 1 - (j : ℝ)) * f j * (Real.log j)⁻¹ := by
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hb : w n * tri f n ≤ tri (fun j => f j * w j) n :=
    sub_nonneg.mp (rem_nonneg f hf n hn).2
  have hp : 0 ≤ w n * tri f n := mul_nonneg (inv_nonneg.mpr hl.le) (hf n hn)
  simpa only [tri, w, ← mul_assoc] using hp.trans hb

end AttackOnTPC.RHTPC
