import OddZetaConditional.Zeta3BetaOptimizer

/-!
# A finite optimizer for the once-shifted beta kernel

The new residues are obtained from the existing order-(n+1) residues by
the factor (i-n-1)/(i+1). The last residue vanishes. Existing Cauchy
evaluations at 1,2,...,n+3 then give normalization and the shifted
kernel equation, without a new interpolation construction.

This independent edge proves finite rational identities and their real
casts. It imports no new Cauchy-comparison edge or actual-root bridge.

PREPARED_SOURCE: static preparation only; native acceptance of these
new proof bodies is unobserved.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.Zeta3ShiftedBetaOptimizerEdge

open scoped BigOperators

def levelDen (n : ℕ) : ℚ :=
  ((n : ℚ) + 1) * ((n : ℚ) + 2) ^ 2 * ((n : ℚ) + 3)

def levelRat (n : ℕ) : ℚ := 1 / levelDen n

/-- Reweight the existing residues at one higher order. -/
def fullResidue (n : ℕ) (i : Fin (n + 2)) : ℚ :=
  Zeta3BetaOptimizer.residue (n + 1) i *
    (((i.val : ℚ) - ((n : ℚ) + 1)) / ((i.val : ℚ) + 1))

/-- Remove the identically zero final coefficient. -/
def residue (n : ℕ) (i : Fin (n + 1)) : ℚ :=
  fullResidue n i.castSucc

theorem fullResidue_last (n : ℕ) :
    fullResidue n (Fin.last (n + 1)) = 0 := by
  simp only [fullResidue, Fin.val_last, Nat.cast_add, Nat.cast_one,
    sub_self, zero_div, mul_zero]

private theorem fullResidue_split (n : ℕ) (i : Fin (n + 2)) :
    fullResidue n i = Zeta3BetaOptimizer.residue (n + 1) i -
      ((n : ℚ) + 2) *
        (Zeta3BetaOptimizer.residue (n + 1) i / ((i.val : ℚ) + 1)) := by
  have hi : 0 < (i.val : ℚ) + 1 := by positivity
  unfold fullResidue
  field_simp [hi.ne'] <;> ring

private theorem fullResidue_sum (n : ℕ) :
    (∑ i, fullResidue n i) = levelDen n / 2 := by
  have h0 := Zeta3BetaOptimizer.residue_cauchy_sum (n + 1) 0 (by omega)
  have h0' :
      (∑ i, Zeta3BetaOptimizer.residue (n + 1) i / ((i.val : ℚ) + 1)) =
        Zeta3BetaOptimizer.gamma (n + 1) - 1 := by
    simpa only [Nat.cast_zero, zero_add, add_comm] using h0
  calc
    (∑ i, fullResidue n i) =
        (∑ i, Zeta3BetaOptimizer.residue (n + 1) i) -
          ((n : ℚ) + 2) *
            (∑ i, Zeta3BetaOptimizer.residue (n + 1) i / ((i.val : ℚ) + 1)) := by
      simp_rw [fullResidue_split]
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ = levelDen n / 2 := by
      rw [Zeta3BetaOptimizer.residue_sum, h0']
      simp only [Zeta3BetaOptimizer.scale, Zeta3BetaOptimizer.gamma, levelDen,
        Nat.cast_add, Nat.cast_one]
      ring

/-- The exact shifted normalization coefficient. -/
theorem residue_sum (n : ℕ) : (∑ i, residue n i) = levelDen n / 2 := by
  have h := fullResidue_sum n
  rw [Fin.sum_univ_castSucc, fullResidue_last, add_zero] at h
  change (∑ i : Fin (n + 1), fullResidue n i.castSucc) = levelDen n / 2
  exact h

private theorem fullResidue_cauchy_transform (n : ℕ) (z : ℚ) (hz : 1 < z) :
    (∑ i, fullResidue n i / (z + (i.val : ℚ))) =
      ((z + (n : ℚ) + 1) / (z - 1)) *
        (∑ i, Zeta3BetaOptimizer.residue (n + 1) i / (z + (i.val : ℚ))) -
      (((n : ℚ) + 2) / (z - 1)) *
        (∑ i, Zeta3BetaOptimizer.residue (n + 1) i / (1 + (i.val : ℚ))) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hi : 0 < (i.val : ℚ) + 1 := by positivity
  have hi0 : 0 ≤ (i.val : ℚ) := Nat.cast_nonneg _
  have hzi : 0 < z + (i.val : ℚ) := by linarith
  have hi1 : (1 : ℚ) + (i.val : ℚ) = (i.val : ℚ) + 1 := by ring
  rw [hi1]
  unfold fullResidue
  field_simp [hi.ne', hzi.ne', (sub_pos.mpr hz).ne'] <;> ring

private theorem fullResidue_cauchy_sum (n j : ℕ) (hj : j < n + 2) :
    (∑ i, fullResidue n i / (((j : ℚ) + 2) + (i.val : ℚ))) =
      Zeta3BetaOptimizer.gamma (n + 1) - ((n : ℚ) + 2) - ((j : ℚ) + 2) := by
  have hj0 : 0 ≤ (j : ℚ) := Nat.cast_nonneg _
  have hz : (1 : ℚ) < (j : ℚ) + 2 := by linarith
  rw [fullResidue_cauchy_transform n _ hz]
  have h0 := Zeta3BetaOptimizer.residue_cauchy_sum (n + 1) 0 (by omega)
  have h1 := Zeta3BetaOptimizer.residue_cauchy_sum (n + 1) (j + 1) (by omega)
  simp only [Nat.cast_zero, zero_add] at h0
  simp only [Nat.cast_add, Nat.cast_one] at h1
  have hnode : ((j : ℚ) + 1) + 1 = (j : ℚ) + 2 := by ring
  rw [hnode] at h1
  rw [h1, h0]
  field_simp [(sub_pos.mpr hz).ne'] <;> ring

/-- The shifted Cauchy transform is linear at nodes 2,...,n+3. -/
theorem residue_cauchy_sum (n j : ℕ) (hj : j < n + 2) :
    (∑ i, residue n i / (((j : ℚ) + 2) + (i.val : ℚ))) =
      Zeta3BetaOptimizer.gamma (n + 1) - ((n : ℚ) + 2) - ((j : ℚ) + 2) := by
  have h := fullResidue_cauchy_sum n j hj
  rw [Fin.sum_univ_castSucc, fullResidue_last, zero_div, add_zero] at h
  change (∑ i : Fin (n + 1),
      fullResidue n i.castSucc / (((j : ℚ) + 2) + (i.val : ℚ))) = _
  exact h

/-- Two adjacent shifted Cauchy evaluations give the shifted beta row. -/
theorem residue_shifted_row (n : ℕ) (j : Fin (n + 1)) :
    (∑ i, (1 / (2 * ((j.val : ℚ) + (i.val : ℚ) + 2) *
        ((j.val : ℚ) + (i.val : ℚ) + 3))) * residue n i) = 1 / 2 := by
  have h0 := residue_cauchy_sum n j.val (by omega)
  have h1 := residue_cauchy_sum n (j.val + 1) (by omega)
  simp only [Nat.cast_add, Nat.cast_one] at h1
  have hnode : ((j.val : ℚ) + 1) + 2 = (j.val : ℚ) + 3 := by ring
  rw [hnode] at h1
  have he :
      (∑ i, (1 / (2 * ((j.val : ℚ) + (i.val : ℚ) + 2) *
          ((j.val : ℚ) + (i.val : ℚ) + 3))) * residue n i) =
        (1 / 2) * ((∑ i, residue n i / (((j.val : ℚ) + 2) + (i.val : ℚ))) -
          ∑ i, residue n i / (((j.val : ℚ) + 3) + (i.val : ℚ))) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have h2 : 0 < (j.val : ℚ) + (i.val : ℚ) + 2 := by positivity
    have h3 : 0 < (j.val : ℚ) + (i.val : ℚ) + 3 := by positivity
    have ha : ((j.val : ℚ) + 2) + (i.val : ℚ) =
        (j.val : ℚ) + (i.val : ℚ) + 2 := by ring
    have hb : ((j.val : ℚ) + 3) + (i.val : ℚ) =
        (j.val : ℚ) + (i.val : ℚ) + 3 := by ring
    rw [ha, hb]
    field_simp [h2.ne', h3.ne'] <;> ring
  rw [he, h0, h1]
  ring

theorem levelDen_pos (n : ℕ) : 0 < levelDen n := by
  unfold levelDen
  positivity

/-- Constructed normalized rational coefficients of the shifted kernel. -/
def coefficientsRat (n : ℕ) (i : Fin (n + 1)) : ℚ :=
  (2 * levelRat n) * residue n i

theorem coefficientsRat_sum (n : ℕ) : (∑ i, coefficientsRat n i) = 1 := by
  simp only [coefficientsRat]
  rw [← Finset.mul_sum, residue_sum]
  unfold levelRat
  field_simp [(levelDen_pos n).ne'] <;> ring

theorem coefficientsRat_shifted_row (n : ℕ) (j : Fin (n + 1)) :
    (∑ i, (1 / (2 * ((j.val : ℚ) + (i.val : ℚ) + 2) *
        ((j.val : ℚ) + (i.val : ℚ) + 3))) * coefficientsRat n i) =
      levelRat n := by
  calc
    (∑ i, (1 / (2 * ((j.val : ℚ) + (i.val : ℚ) + 2) *
        ((j.val : ℚ) + (i.val : ℚ) + 3))) * coefficientsRat n i) =
        (2 * levelRat n) * ∑ i, (1 / (2 * ((j.val : ℚ) + (i.val : ℚ) + 2) *
          ((j.val : ℚ) + (i.val : ℚ) + 3))) * residue n i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold coefficientsRat
      ring
    _ = levelRat n := by rw [residue_shifted_row]; ring

def coefficients (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  (coefficientsRat n i : ℝ)

theorem coefficients_sum (n : ℕ) : (∑ i, coefficients n i) = 1 := by
  change (∑ i, (coefficientsRat n i : ℝ)) = 1
  exact_mod_cast coefficientsRat_sum n

theorem levelRat_cast (n : ℕ) :
    (levelRat n : ℝ) =
      1 / (((n : ℝ) + 1) * ((n : ℝ) + 2) ^ 2 * ((n : ℝ) + 3)) := by
  simp [levelRat, levelDen]

theorem coefficients_shifted_row (n : ℕ) (j : Fin (n + 1)) :
    (∑ i, (1 / (2 * ((j.val : ℝ) + (i.val : ℝ) + 2) *
        ((j.val : ℝ) + (i.val : ℝ) + 3))) * coefficients n i) =
      (levelRat n : ℝ) := by
  change (∑ i, (1 / (2 * ((j.val : ℝ) + (i.val : ℝ) + 2) *
      ((j.val : ℝ) + (i.val : ℝ) + 3))) * (coefficientsRat n i : ℝ)) =
    (levelRat n : ℝ)
  have h := congrArg (fun q : ℚ => (q : ℝ)) (coefficientsRat_shifted_row n j)
  push_cast at h
  exact h

/-- Every finite shifted beta kernel has an explicitly constructed
normalized vector at its exact reciprocal quartic level. -/
theorem shifted_beta_optimizer_exists (n : ℕ) :
    ∃ d : Fin (n + 1) → ℝ, (∑ i, d i) = 1 ∧
      ∀ j : Fin (n + 1),
        (∑ i, (1 / (2 * ((j.val : ℝ) + (i.val : ℝ) + 2) *
          ((j.val : ℝ) + (i.val : ℝ) + 3))) * d i) =
          1 / (((n : ℝ) + 1) * ((n : ℝ) + 2) ^ 2 * ((n : ℝ) + 3)) := by
  refine ⟨coefficients n, coefficients_sum n, ?_⟩
  intro j
  have h := coefficients_shifted_row n j
  rw [levelRat_cast] at h
  exact h

end AttackOnZeta.Zeta3ShiftedBetaOptimizerEdge
