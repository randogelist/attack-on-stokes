import Spine.OddTail
import Spine.HalfFull

/-! Separating odd and even frequencies of a finite cosine series.
Zero extension keeps the same summation range for both components. -/

namespace SteklovOdd

noncomputable def oddPart (v : ℕ → ℝ) (N i : ℕ) : ℝ :=
  if 2 * i < N then v (2 * i) else 0

noncomputable def evenPart (v : ℕ → ℝ) (N i : ℕ) : ℝ :=
  if 2 * i + 1 < N then v (2 * i + 1) else 0

private theorem double_range_split (g : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range (2 * N), g i) =
      (∑ i ∈ Finset.range N, g (2 * i)) + ∑ i ∈ Finset.range N, g (2 * i + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * N.succ = 2 * N + 1 + 1 by omega,
      Finset.sum_range_succ g (2 * N + 1), Finset.sum_range_succ g (2 * N), ih,
      Finset.sum_range_succ (fun i => g (2 * i)) N,
      Finset.sum_range_succ (fun i => g (2 * i + 1)) N]
    ring

private theorem prefix_split (v : ℕ → ℝ) (N : ℕ) (g : ℕ → ℝ → ℝ)
    (hz : ∀ i, g i 0 = 0) :
    (∑ i ∈ Finset.range N, g i (v i)) =
      (∑ i ∈ Finset.range N, g (2 * i) (oddPart v N i)) +
        ∑ i ∈ Finset.range N, g (2 * i + 1) (evenPart v N i) := by
  let u (i : ℕ) := if i < N then v i else 0
  calc
    _ = ∑ i ∈ Finset.range N, g i (u i) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [show u i = v i from if_pos (Finset.mem_range.mp hi)]
    _ = ∑ i ∈ Finset.range (2 * N), g i (u i) := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
      intro i _ hi
      have h : ¬ i < N := fun hlt => hi (Finset.mem_range.mpr hlt)
      rw [show u i = 0 from if_neg h, hz]
    _ = _ := double_range_split (fun i => g i (u i)) N

private theorem even_frequency_cast (i : ℕ) :
    ((2 * i + 1 + 1 : ℕ) : ℝ) = 2 * ((i + 1 : ℕ) : ℝ) := by
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  ring

theorem halfSeries_split (v : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    halfSeries v N x = oddWave (oddPart v N) N x + halfSeries (evenPart v N) N (2 * x) := by
  refine (prefix_split v N (fun i c => c * Real.cos (((i + 1 : ℕ) : ℝ) * x))
    (fun _ => zero_mul _)).trans ?_
  unfold oddWave halfSeries
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl ?_)
  intro i _
  change evenPart v N i * Real.cos (((2 * i + 1 + 1 : ℕ) : ℝ) * x) =
    evenPart v N i * Real.cos (((i + 1 : ℕ) : ℝ) * (2 * x))
  rw [even_frequency_cast, mul_comm 2 (((i + 1 : ℕ) : ℝ)), mul_assoc]

theorem halfCost_split (v : ℕ → ℝ) (N : ℕ) :
    halfCost v N = oddCost (oddPart v N) N + 2 * halfCost (evenPart v N) N := by
  have hs : (∑ i ∈ Finset.range N, ((i + 1 : ℕ) : ℝ) * (v i) ^ 2) =
      (∑ i ∈ Finset.range N, ((2 * i + 1 : ℕ) : ℝ) * (oddPart v N i) ^ 2) +
        ∑ i ∈ Finset.range N, ((2 * i + 1 + 1 : ℕ) : ℝ) * (evenPart v N i) ^ 2 :=
    prefix_split v N (fun i c => ((i + 1 : ℕ) : ℝ) * c ^ 2) (fun _ => by simp)
  have he : (∑ i ∈ Finset.range N, ((2 * i + 1 + 1 : ℕ) : ℝ) * (evenPart v N i) ^ 2) =
      2 * ∑ i ∈ Finset.range N, ((i + 1 : ℕ) : ℝ) * (evenPart v N i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [even_frequency_cast, mul_assoc]
  unfold halfCost oddCost
  rw [hs, he]
  ring

theorem halfSeries_even_reflect (v : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    halfSeries v N (2 * (Real.pi - x)) = halfSeries v N (2 * x) := by
  unfold halfSeries
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [mul_sub 2, mul_sub, Real.cos_nat_mul_two_pi_sub]

end SteklovOdd
