import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.EvenRows
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The even binomial row and its diagonal correction contract bounded
differences. The largest row mass occurs at the first odd zeta site.
-/

noncomputable section

namespace Secondgen.Admission.Anchored

def rowWeight (k j : ℕ) : ℝ :=
  ((2 * j + 2).choose (2 * k + 2) : ℝ) * (1 / 2 : ℝ) ^ (2 * j + 2)

def D (v : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑' j, rowWeight k j * v j

def P (v : ℕ → ℝ) (k : ℕ) : ℝ :=
  (D v k + (1 / 2 : ℝ) ^ (2 * k + 2) * v k) / 2

theorem rowWeight_nonneg (k j : ℕ) : 0 ≤ rowWeight k j := by
  unfold rowWeight
  positivity

theorem rowWeight_hasSum (k : ℕ) :
    HasSum (rowWeight k) (1 + 1 / (3 : ℝ) ^ (2 * k + 3)) := by
  change HasSum (fun j => rowWeight k j) _
  simpa only [rowWeight, mul_one, one_pow, div_one,
    show (2 : ℝ) - 1 = 1 by norm_num, show (2 : ℝ) + 1 = 3 by norm_num]
    using even_row k 1 le_rfl

/-- A bounded input gives an absolutely summable weighted row. -/
theorem row_summable {v : ℕ → ℝ} {B : ℝ} (hb : ∀ j, |v j| ≤ B) (k : ℕ) :
    Summable (fun j => rowWeight k j * v j) := by
  apply Summable.of_norm_bounded ((rowWeight_hasSum k).mul_right B).summable
  intro j
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rowWeight_nonneg k j)]
  exact mul_le_mul_of_nonneg_left (hb j) (rowWeight_nonneg k j)

/-- The two rows converge or diverge together since their difference
is absolutely summable. In the latter case both totalized sums vanish. -/
theorem D_difference_bound {v w : ℕ → ℝ} {B : ℝ}
    (hb : ∀ j, |v j - w j| ≤ B) (k : ℕ) :
    |D v k - D w k| ≤ (1 + 1 / (3 : ℝ) ^ (2 * k + 3)) * B := by
  let f (j : ℕ) := rowWeight k j * v j
  let g (j : ℕ) := rowWeight k j * w j
  have hg := (rowWeight_hasSum k).mul_right B
  have hdom (j : ℕ) : ‖f j - g j‖ ≤ rowWeight k j * B := by
    unfold f g
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (rowWeight_nonneg k j)]
    exact mul_le_mul_of_nonneg_left (hb j) (rowWeight_nonneg k j)
  have hs : Summable (fun j => f j - g j) :=
    Summable.of_norm_bounded hg.summable hdom
  change |(∑' j, f j) - (∑' j, g j)| ≤ _
  by_cases hf : Summable f
  · have hw : Summable g := by simpa only [sub_sub_cancel] using hf.sub hs
    rw [← Real.norm_eq_abs]
    exact (hf.hasSum.sub hw.hasSum).norm_le_of_bounded hg hdom
  · have hw : ¬ Summable g := by
      intro hw
      apply hf
      simpa only [sub_add_cancel] using hs.add hw
    rw [tsum_eq_zero_of_not_summable hf, tsum_eq_zero_of_not_summable hw,
      sub_self, abs_zero]
    exact mul_nonneg (by positivity) ((abs_nonneg _).trans (hb 0))

theorem P_contraction {v w : ℕ → ℝ} {B : ℝ}
    (hb : ∀ j, |v j - w j| ≤ B) (k : ℕ) :
    |P v k - P w k| ≤ (139 / 216 : ℝ) * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  have h3 : 1 / (3 : ℝ) ^ (2 * k + 3) ≤ 1 / 27 := by
    calc
      _ ≤ 1 / (3 : ℝ) ^ 3 :=
        one_div_pow_le_one_div_pow_of_le (by norm_num) (Nat.le_add_left 3 (2 * k))
      _ ≤ _ := by norm_num
  have h2 : (1 / 2 : ℝ) ^ (2 * k + 2) ≤ 1 / 4 := by
    rw [one_div_pow]
    calc
      _ ≤ 1 / (2 : ℝ) ^ 2 :=
        one_div_pow_le_one_div_pow_of_le (by norm_num) (Nat.le_add_left 2 (2 * k))
      _ ≤ _ := by norm_num
  have hD := (D_difference_bound hb k).trans
    (mul_le_mul_of_nonneg_right (add_le_add_right h3 1) hB)
  have hd : |(1 / 2 : ℝ) ^ (2 * k + 2) * (v k - w k)| ≤ (1 / 4 : ℝ) * B := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (2 * k + 2))]
    exact mul_le_mul h2 (hb k) (abs_nonneg _) (by norm_num)
  have he : P v k - P w k =
      (D v k - D w k + (1 / 2 : ℝ) ^ (2 * k + 2) * (v k - w k)) / 2 := by
    unfold P
    ring
  rw [he, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine (div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  linarith only [hD, hd]

/-- Uniqueness needs only bounded distance between two solutions. -/
theorem P_fixed_unique {r v w : ℕ → ℝ}
    (hv : ∀ k, v k = r k + P v k) (hw : ∀ k, w k = r k + P w k)
    (hb : ∃ B : ℝ, ∀ j, |v j - w j| ≤ B) : v = w := by
  obtain ⟨B, hB⟩ := hb
  let d (j : ℕ) := |v j - w j|
  have hbd : BddAbove (Set.range d) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact hB j
  let M := ⨆ j, d j
  have hm (j : ℕ) : |v j - w j| ≤ M := le_ciSup hbd j
  have hc : M ≤ (139 / 216 : ℝ) * M := by
    change (⨆ j, d j) ≤ _
    apply ciSup_le
    intro j
    have he : v j - w j = P v j - P w j := by
      rw [hv j, hw j]
      ring
    change |v j - w j| ≤ _
    rw [he]
    exact P_contraction hm j
  funext j
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  exact le_antisymm ((hm j).trans (by linarith only [hc])) (abs_nonneg _)

theorem P_bounded_unique {r v w : ℕ → ℝ}
    (hv : ∀ k, v k = r k + P v k) (hw : ∀ k, w k = r k + P w k)
    (bv : ∃ B : ℝ, ∀ j, |v j| ≤ B) (bw : ∃ C : ℝ, ∀ j, |w j| ≤ C) :
    v = w := by
  obtain ⟨B, hB⟩ := bv
  obtain ⟨C, hC⟩ := bw
  exact P_fixed_unique hv hw ⟨B + C, fun j =>
    (abs_sub _ _).trans (add_le_add (hB j) (hC j))⟩

#print axioms P_contraction
#print axioms P_fixed_unique
#print axioms P_bounded_unique

end Secondgen.Admission.Anchored

end
