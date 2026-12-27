import OldroydBConcentration.Spine.Concentration

/-!
Comparison in the probability normalization. The total measure of all
(shift,run) pairs is A E₃. The published test does not impose a local
correlation threshold on the selected run.
-/
noncomputable section
namespace OldroydBConcentration
open Finset
open scoped Classical

def publishedMass (N : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Icc 1 N, x n *
    (if (19/20 : ℝ) * E3 N x < corr x n (Icc 1 N) then
      ∑ J ∈ runs N n x, if 18 ≤ J.card then energy x J else 0
     else 0)

def share (N : ℕ) (x : ℕ → ℝ) (D H : ℕ) (t : ℝ) : ℝ :=
  X N x D H t / (A N x * E3 N x)

theorem mass_total (N : ℕ) (x : ℕ → ℝ) :
    (∑ n ∈ Icc 1 N, x n * ∑ J ∈ runs N n x, energy x J) = A N x * E3 N x := by
  unfold A
  rw [sum_mul]
  refine sum_congr rfl fun n hn => ?_
  have h : (∑ J ∈ runs N n x, energy x J) = E3 N x := by
    rw [← energy_eq N x]
    exact sum_runs N n x (fun i => (u x i)^2) (mem_Icc.mp hn).1
      (fun i hi => by simp [u, hi])
  rw [h]

private lemma nonnegEnergy (x : ℕ → ℝ) (J : Finset ℕ) : 0 ≤ energy x J :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem included_T (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) :
    X N x 18 20 (19/20) ≤ publishedMass N x := by
  unfold X publishedMass
  refine sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ (hx n)
  by_cases hn : (19/20 : ℝ) * E3 N x < corr x n (Icc 1 N)
  · rw [if_pos hn, if_pos hn]
    refine sum_le_sum fun J _ => ?_
    by_cases h : Good x n 18 20 (19/20) J
    · rw [if_pos h, if_pos h.1]
    · rw [if_neg h]
      split
      · exact nonnegEnergy x J
      · exact le_rfl
  · rw [if_neg hn, if_neg hn]

theorem share_unit (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (pos : 0 < A N x * E3 N x) (D H : ℕ) (t : ℝ) :
    share N x D H t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold share
  constructor
  · apply div_nonneg _ pos.le
    unfold X
    refine sum_nonneg fun n _ => mul_nonneg (hx n) ?_
    split
    · refine sum_nonneg fun J _ => ?_
      split
      · exact nonnegEnergy x J
      · exact le_rfl
    · exact le_rfl
  · rw [div_le_iff₀ pos, one_mul, ← mass_total N x]
    unfold X
    refine sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ (hx n)
    split
    · refine sum_le_sum fun J _ => ?_
      split
      · exact le_rfl
      · exact nonnegEnergy x J
    · exact sum_nonneg fun J _ => nonnegEnergy x J

theorem normalized_bound {c a b v z : ℝ} (hv : 0 < v) (h : c ≤ a*v+b*z) :
    c/v ≤ a + b*(z/v) := by
  calc
    c/v ≤ (a*v+b*z)/v := div_le_div_of_nonneg_right h hv.le
    _ = _ := by field_simp [hv.ne'] <;> ring

end OldroydBConcentration
