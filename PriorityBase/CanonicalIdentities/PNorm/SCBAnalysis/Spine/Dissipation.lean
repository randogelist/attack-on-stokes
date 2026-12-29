import PNorm.SCBAnalysis.Spine.Foundation

/-!
# BX72–BX73. Kinetic loss on logarithmic height cells

The parameter `r` is the smoothing ratio, equal to `2^(-1/4)` in (205).
The finite telescoping identity retains the final boundary term.
The analytic identification of the cells with kinetic loss is upstream.
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace PNorm.SCBAnalysis

/-- The nonnegative smoothed sequence in (205). -/
def smoothLoss (r : ℝ) (loss : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (i + 1), r ^ (i - j) * loss j

theorem smoothLoss_nonneg {r : ℝ} {loss : ℕ → ℝ}
    (hr : 0 ≤ r) (hl : ∀ i, 0 ≤ loss i) (i : ℕ) :
    0 ≤ smoothLoss r loss i := by
  unfold smoothLoss
  exact Finset.sum_nonneg fun j _ => mul_nonneg (pow_nonneg hr _) (hl j)

theorem loss_le_smoothLoss {r : ℝ} {loss : ℕ → ℝ}
    (hr : 0 ≤ r) (hl : ∀ i, 0 ≤ loss i) (i : ℕ) :
    loss i ≤ smoothLoss r loss i := by
  unfold smoothLoss
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ =>
    mul_nonneg (pow_nonneg hr _) (hl j))

theorem smoothLoss_succ (r : ℝ) (loss : ℕ → ℝ) (i : ℕ) :
    smoothLoss r loss (i + 1) = r * smoothLoss r loss i + loss (i + 1) := by
  unfold smoothLoss
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
  refine congrArg (fun z : ℝ => z + loss (i + 1)) ?_
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hji := Finset.mem_range.mp hj
  have he : i + 1 - j = i - j + 1 := by omega
  rw [he, pow_succ]
  ring

/-- Exact conservation with the unspent geometric tail retained. -/
theorem smoothLoss_balance (r : ℝ) (loss : ℕ → ℝ) (n : ℕ) :
    (1 - r) * (∑ i ∈ Finset.range (n + 1), smoothLoss r loss i) +
        r * smoothLoss r loss n =
      ∑ i ∈ Finset.range (n + 1), loss i := by
  induction n with
  | zero =>
      simp [smoothLoss]
      ring
  | succ n ih =>
      calc
        _ = (1 - r) * (∑ i ∈ Finset.range (n + 1), smoothLoss r loss i) +
              r * smoothLoss r loss n + loss (n + 1) := by
          rw [Finset.sum_range_succ, smoothLoss_succ]
          ring
        _ = _ := by
          rw [ih]
          symm
          rw [Finset.sum_range_succ]

/-- A single loss cap controls arbitrary finite subcollections of cells.
In particular gaps between successive budgets do not consume extra mass. -/
theorem smoothLoss_bound {r L : ℝ} {loss : ℕ → ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) (hl : ∀ i, 0 ≤ loss i)
    (hc : ∀ S : Finset ℕ, ∑ i ∈ S, loss i ≤ L) (S : Finset ℕ) :
    ∑ i ∈ S, smoothLoss r loss i ≤ L / (1 - r) := by
  let n := S.sup (fun i => i)
  have hsub : S ⊆ Finset.range (n + 1) := by
    intro i hi
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    exact Finset.le_sup (f := fun j : ℕ => j) hi
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), smoothLoss r loss i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun i _ _ => smoothLoss_nonneg hr hl i)
    _ ≤ _ := by
      apply (le_div_iff₀ (sub_pos.mpr hr1)).mpr
      rw [mul_comm]
      calc
        _ ≤ (1 - r) * (∑ i ∈ Finset.range (n + 1), smoothLoss r loss i) +
              r * smoothLoss r loss n :=
          le_add_of_nonneg_right (mul_nonneg hr (smoothLoss_nonneg hr hl n))
        _ = ∑ i ∈ Finset.range (n + 1), loss i := smoothLoss_balance r loss n
        _ ≤ L := hc _

/-- The algebraic end of BX73. Here `h` is the fourth-power form of
the integrated estimate beneath (211), after renaming its constant. -/
theorem cell_product_lower {l b A c : ℝ}
    (hl : 0 ≤ l) (hlb : l ≤ b) (hA : 0 ≤ A) (hc : 0 ≤ c)
    (h : c ^ 7 ≤ l ^ 4 * b ^ 3 * A ^ 7) : c ≤ A * b := by
  have hb := hl.trans hlb
  have hab := mul_nonneg hA hb
  rcases hc.eq_or_lt with hz | hcpos
  · exact hz.ge.trans hab
  have hp : c ^ 7 ≤ (A * b) ^ 7 := calc
    _ ≤ l ^ 4 * b ^ 3 * A ^ 7 := h
    _ ≤ b ^ 4 * b ^ 3 * A ^ 7 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hlb 4) (pow_nonneg hb 3))
        (pow_nonneg hA 7)
    _ = _ := by ring
  by_contra hneg
  have hlt : A * b < c := lt_of_not_ge hneg
  apply (not_lt_of_ge hp)
  calc
    (A * b) ^ 7 = (A * b) ^ 6 * (A * b) := by ring
    _ ≤ c ^ 6 * (A * b) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hab hlt.le 6) hab
    _ < c ^ 6 * c := mul_lt_mul_of_pos_left hlt (pow_pos hcpos 6)
    _ = c ^ 7 := by ring

end PNorm.SCBAnalysis

end
