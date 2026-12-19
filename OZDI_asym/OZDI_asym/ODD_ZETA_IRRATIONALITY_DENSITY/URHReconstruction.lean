import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.OmittedAnchors

/-!
# Reconstructing a finite prefix from a tail with one missing site

Each sweep reads the previous array at indices strictly above the target,
skipping the missing site. The half-scale and full-scale identities give
two linear equations whose common intercept recovers the target. Each
sweep extends the exact part of the array by one index toward zero.
-/

noncomputable section

namespace Secondgen.Admission.Anchored

open OZDIAsym.OddDensity

private def tailSeed (B n : ℕ) (y : ℕ → ℝ) (j : ℕ) : ℝ :=
  if B < j ∧ j ≠ n then y j else 0

private def readTerm (k n : ℕ) (u : ℕ → ℝ) (t : ℚ) (j : ℕ) : ℝ :=
  if k < j ∧ j ≠ n then (coeff k t j : ℝ) * u j else 0

def rowReading (k n : ℕ) (u : ℕ → ℝ) (t R : ℚ) : ℂ :=
  1 + (slope k n t : ℂ) +
    ((R : ℂ) - ((∑' j, readTerm k n u t j : ℝ) : ℂ)) / (coeff k t k : ℂ)

private def solveSite (k n : ℕ) (u : ℕ → ℝ) : ℝ :=
  let a := (slope k n (1/2) : ℂ)
  let b := (slope k n 1 : ℂ)
  let v := rowReading k n u (1/2) (1/3^(2*k+2))
  let w := rowReading k n u 1 ((1+1/2^(2*k+2))/2)
  ((a * w - b * v) / (a - b) - 1).re

private def sweeps (B n : ℕ) (v : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => v
  | m + 1 => fun k =>
      if k ≤ B then solveSite k n (sweeps B n v m) else sweeps B n v m k

/-- Keep only the input beyond B, omit n, then update the prefix B+1 times. -/
def reconstruct (B n : ℕ) (y : ℕ → ℝ) : ℕ → ℝ :=
  sweeps B n (tailSeed B n y) (B + 1)

/-- Changing all discarded entries arbitrarily leaves the output unchanged. -/
theorem reconstruct_congr {B n : ℕ} {y z : ℕ → ℝ}
    (h : ∀ j, B < j → j ≠ n → y j = z j) :
    reconstruct B n y = reconstruct B n z := by
  have he : tailSeed B n y = tailSeed B n z := by
    funext j
    by_cases hj : B < j ∧ j ≠ n
    · simp only [tailSeed, if_pos hj, h j hj.1 hj.2]
    · simp only [tailSeed, if_neg hj]
  unfold reconstruct
  rw [he]

theorem reconstruct_omitted {B n : ℕ} (hn : B < n) (y : ℕ → ℝ) :
    reconstruct B n y n = 0 := by
  have h (m : ℕ) : sweeps B n (tailSeed B n y) m n = 0 := by
    induction m with
    | zero => simp [sweeps, tailSeed]
    | succ m ih => simp only [sweeps, if_neg (not_le_of_gt hn), ih]
  exact h (B + 1)

theorem rowReading_eq {k n : ℕ} {u : ℕ → ℝ}
    (hu : ∀ j, k < j → j ≠ n → u j = centered j) (t R : ℚ) :
    rowReading k n u t R = recovered k n t R := by
  have he : readTerm k n u t = omitTerm k n t := by
    funext j
    by_cases hj : k < j ∧ j ≠ n
    · simp only [readTerm, omitTerm, if_pos hj, hu j hj.1 hj.2]
    · simp only [readTerm, omitTerm, if_neg hj]
  unfold rowReading recovered
  rw [he]

private theorem mixed_intercept (x y : ℂ) {a b : ℚ} (hne : a ≠ b) :
    ((a : ℂ) * mix x y b - (b : ℂ) * mix x y a) / ((a : ℂ) - (b : ℂ)) = x := by
  have hab : (a : ℂ) ≠ (b : ℂ) := by exact_mod_cast hne
  rw [div_eq_iff (sub_ne_zero.mpr hab)]
  unfold mix
  ring

private theorem solveSite_eq {k n : ℕ} (hn : k < n) {u : ℕ → ℝ}
    (hu : ∀ j, k < j → j ≠ n → u j = centered j) :
    solveSite k n u = centered k := by
  have h₁ : HasSum (fun j => (coeff k (1/2) j : ℝ) * centered j)
      ((1/3^(2*k+2) : ℚ) : ℝ) := by
    simpa [coeff] using dyadic_centered k
  have h₂ : HasSum (fun j => (coeff k 1 j : ℝ) * centered j)
      (((1+1/2^(2*k+2))/2 : ℚ) : ℝ) := by
    simpa [coeff] using full_centered k
  dsimp only [solveSite]
  rw [rowReading_eq hu, rowReading_eq hu, recover_mix hn (by norm_num) h₁,
    recover_mix hn (by norm_num) h₂, mixed_intercept _ _ (slope_ne hn),
    ← centered_Z k, Complex.ofReal_re]

/-- After m simultaneous sweeps every site k with k+m > B is exact, apart from n. -/
private theorem sweeps_eq {B n : ℕ} (hn : B < n) {v : ℕ → ℝ}
    (hv : ∀ j, B < j → j ≠ n → v j = centered j) (m : ℕ) :
    ∀ k, B < k + m → k ≠ n → sweeps B n v m k = centered k := by
  induction m with
  | zero =>
    intro k hk hkn
    rw [sweeps]
    exact hv k (by omega) hkn
  | succ m ih =>
    intro k hk hkn
    simp only [sweeps]
    by_cases hkb : k ≤ B
    · rw [if_pos hkb]
      apply solveSite_eq (lt_of_le_of_lt hkb hn)
      intro j hj hjn
      exact ih j (by omega) hjn
    · rw [if_neg hkb]
      exact ih k (by omega) hkn

theorem reconstruct_eq_of_ne {B n : ℕ} (hn : B < n) {y : ℕ → ℝ}
    (hy : ∀ j, B < j → j ≠ n → y j = centered j) {k : ℕ} (hk : k ≠ n) :
    reconstruct B n y k = centered k := by
  have hv : ∀ j, B < j → j ≠ n → tailSeed B n y j = centered j := by
    intro j hj hjn
    rw [tailSeed, if_pos (And.intro hj hjn), hy j hj hjn]
  exact sweeps_eq hn hv (B + 1) k (by omega) hk

theorem reconstruct_eq {B n : ℕ} (hn : B < n) {y : ℕ → ℝ}
    (hy : ∀ j, B < j → j ≠ n → y j = centered j) {k : ℕ} (hk : k ≤ B) :
    reconstruct B n y k = centered k :=
  reconstruct_eq_of_ne hn hy (lt_of_le_of_lt hk hn).ne

#print axioms reconstruct_congr
#print axioms reconstruct_omitted
#print axioms reconstruct_eq_of_ne
#print axioms reconstruct_eq

end Secondgen.Admission.Anchored

end
