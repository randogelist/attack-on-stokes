import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! BX33. The real sample at i separates binary records. The result is
restricted to this compact subsystem of the full Herglotz cube. -/

set_option autoImplicit false
noncomputable section

namespace EmporerAllDimensions.HerglotzDynamics.Cross

def digitWeight (n : ℕ) : ℝ := 2 / (1 + (4 : ℝ) ^ n)

def reading (x : ℕ → Bool) : ℝ := ∑' n, if x n then digitWeight n else 0

theorem digitWeight_bounds (n : ℕ) :
    (1 / 4 : ℝ) ^ n ≤ digitWeight n ∧ digitWeight n ≤ 2 * (1 / 4 : ℝ) ^ n := by
  have hp : (0 : ℝ) < 4 ^ n := by positivity
  have ho : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  unfold digitWeight
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one]
  constructor
  · apply (div_le_div_iff₀ hp (by positivity)).mpr
    linarith
  · exact div_le_div_of_nonneg_left (by norm_num) hp (by linarith)

private def bitTerm (x : ℕ → Bool) (n : ℕ) : ℝ := if x n then digitWeight n else 0

private theorem bitTerm_bounds (x : ℕ → Bool) (n : ℕ) :
    0 ≤ bitTerm x n ∧ bitTerm x n ≤ 2 * (1 / 4 : ℝ) ^ n := by
  unfold bitTerm
  split
  · exact ⟨by unfold digitWeight; positivity, (digitWeight_bounds n).2⟩
  · exact ⟨le_rfl, by positivity⟩

private theorem majorant_summable : Summable (fun n : ℕ => 2 * (1 / 4 : ℝ) ^ n) :=
  (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left 2

theorem reading_summable (x : ℕ → Bool) :
    Summable (fun n => if x n then digitWeight n else 0) :=
  Summable.of_nonneg_of_le (fun n => (bitTerm_bounds x n).1)
    (fun n => (bitTerm_bounds x n).2) majorant_summable

theorem continuous_reading : Continuous reading := by
  refine continuous_tsum (f := fun n (x : ℕ → Bool) => bitTerm x n) ?_ majorant_summable ?_
  · intro n
    have hc : Continuous (fun b : Bool => if b then digitWeight n else 0) :=
      continuous_of_discreteTopology
    have he : Continuous (fun x : ℕ → Bool => x n) := continuous_apply n
    exact hc.comp he
  · intro n x
    rw [Real.norm_eq_abs, abs_of_nonneg (bitTerm_bounds x n).1]
    exact (bitTerm_bounds x n).2

private def bitTail (x : ℕ → Bool) (n : ℕ) : ℝ := ∑' i : ℕ, bitTerm x (i + n)

private theorem bitTail_bounds (x : ℕ → Bool) (n : ℕ) :
    0 ≤ bitTail x n ∧ bitTail x n ≤ (8 / 3 : ℝ) * (1 / 4 : ℝ) ^ n := by
  have hx : Summable (fun i : ℕ => bitTerm x (i + n)) :=
    (summable_nat_add_iff (f := bitTerm x) n).2 (reading_summable x)
  have hg := (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ))
    (by norm_num) (by norm_num)).mul_left (2 * (1 / 4 : ℝ) ^ n)
  constructor
  · exact tsum_nonneg fun i => (bitTerm_bounds x (i + n)).1
  · calc
      bitTail x n ≤ ∑' i : ℕ, 2 * (1 / 4 : ℝ) ^ n * (1 / 4 : ℝ) ^ i := by
        refine hx.tsum_le_tsum ?_ hg.summable
        intro i
        exact (bitTerm_bounds x (i + n)).2.trans (by rw [pow_add]; exact le_of_eq (by ring))
      _ = (8 / 3 : ℝ) * (1 / 4 : ℝ) ^ n := by rw [hg.tsum_eq]; ring

private theorem reading_split (x : ℕ → Bool) (n : ℕ) :
    reading x = (∑ i ∈ Finset.range n, bitTerm x i) + bitTerm x n + bitTail x (n+1) := by
  have hx : Summable (bitTerm x) := reading_summable x
  have h := hx.sum_add_tsum_nat_add (n+1)
  rw [Finset.sum_range_succ] at h
  exact h.symm

private theorem reading_signed_gap (x y : ℕ → Bool) (n : ℕ)
    (hp : ∀ i, i < n → x i = y i) (hx : x n = true) (hy : y n = false) :
    (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ n ≤ reading x - reading y ∧
    reading x - reading y ≤ (8 / 3 : ℝ) * (1 / 4 : ℝ) ^ n := by
  have hpre : (∑ i ∈ Finset.range n, bitTerm x i) = ∑ i ∈ Finset.range n, bitTerm y i := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    simp only [bitTerm, hp i (Finset.mem_range.mp hi)]
  have bx : bitTerm x n = digitWeight n := by simp [bitTerm, hx]
  have by' : bitTerm y n = 0 := by simp [bitTerm, hy]
  obtain ⟨x₀, x₁⟩ := bitTail_bounds x (n+1)
  obtain ⟨y₀, y₁⟩ := bitTail_bounds y (n+1)
  rw [pow_succ] at x₁ y₁
  rw [reading_split x n, reading_split y n, hpre, bx, by']
  constructor
  · linarith only [x₀, y₁, (digitWeight_bounds n).1]
  · linarith only [x₁, y₀, (digitWeight_bounds n).2]

/-- At the first disagreement, the remaining digits cannot conceal the leading gap. -/
theorem reading_gap (x y : ℕ → Bool) (n : ℕ)
    (hp : ∀ i, i < n → x i = y i) (hd : x n ≠ y n) :
    (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ n ≤ |reading x - reading y| ∧
    |reading x - reading y| ≤ (8 / 3 : ℝ) * (1 / 4 : ℝ) ^ n := by
  have h₀ : (0 : ℝ) ≤ (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ n := by positivity
  cases hx : x n <;> cases hy : y n
  · exact (hd (hx.trans hy.symm)).elim
  · have h := reading_signed_gap y x n (fun i hi => (hp i hi).symm) hy hx
    rw [abs_sub_comm, abs_of_nonneg (h₀.trans h.1)]
    exact h
  · have h := reading_signed_gap x y n hp hx hy
    rw [abs_of_nonneg (h₀.trans h.1)]
    exact h
  · exact (hd (hx.trans hy.symm)).elim

theorem reading_injective : Function.Injective reading := by
  intro x y heq
  classical
  by_contra hne
  have hex : ∃ n, x n ≠ y n := not_forall.mp (fun h => hne (funext h))
  have hp : ∀ i, i < Nat.find hex → x i = y i :=
    fun _ hi => not_not.mp (Nat.find_min hex hi)
  have h := (reading_gap x y _ hp (Nat.find_spec hex)).1
  rw [heq, sub_self, abs_zero] at h
  have hpos : (0 : ℝ) < (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ Nat.find hex := by positivity
  exact (not_le_of_gt hpos) h

@[simp] theorem reading_false : reading (fun _ => false) = 0 := by simp [reading]

theorem reading_eq_zero_iff (x : ℕ → Bool) : reading x = 0 ↔ ∀ n, x n = false := by
  constructor
  · intro h n
    exact congrFun (reading_injective (h.trans reading_false.symm)) n
  · intro h
    have e : x = fun _ => false := funext h
    rw [e, reading_false]

end EmporerAllDimensions.HerglotzDynamics.Cross

end
