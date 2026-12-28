import Variation

/-! Exact factor two after compressing arithmetic supports through the origin. -/
noncomputable section
namespace Peng.Critical
open Finset OMA.S_arxiv_2606_27606

/-- Compress the indices d,2d,3d,... to 1,2,3,... . -/
def compress (d : ℕ) (x : ℕ → ℝ) (i : ℕ) := x (d*i)

variable {N d : ℕ} {x : ℕ → ℝ}

theorem compress_cut (hd : 1 ≤ d) (cut : ∀ i, N < i → x i = 0) :
    ∀ i, N < i → compress d x i = 0 := by
  intro i hi
  exact cut _ (hi.trans_le (Nat.le_mul_of_pos_left i hd))

/-- The extra compressed indices contribute zero, so both sides may use
the same cutoff N even when d does not divide N. -/
theorem sum_compress (hd : 1 ≤ d) (f : ℕ → ℝ)
    (cut : ∀ i, N < i → f i = 0) (supp : ∀ i, ¬ d ∣ i → f i = 0) :
    (∑ i ∈ Icc 1 N, f i) = ∑ i ∈ Icc 1 N, f (d*i) := by
  symm
  have he : (∑ i ∈ Icc 1 N, f (d*i)) =
      ∑ i ∈ (Icc 1 N).filter (fun i => d*i ≤ N), f (d*i) := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro i hi h
    exact cut _ (lt_of_not_ge (fun hle => h (mem_filter.mpr ⟨hi,hle⟩)))
  have he' : (∑ i ∈ Icc 1 N, f i) =
      ∑ i ∈ (Icc 1 N).filter (fun i => d ∣ i), f i := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro i hi h
    exact supp _ (fun hdiv => h (mem_filter.mpr ⟨hi,hdiv⟩))
  rw [he,he']
  refine sum_bij (fun i _ => d*i) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi,hdi⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr
      ⟨(mem_Icc.mp hi).1.trans (Nat.le_mul_of_pos_left i hd),hdi⟩,dvd_mul_right _ _⟩
  · intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_left hd h
  · intro j hj
    obtain ⟨hj,⟨i,rfl⟩⟩ := mem_filter.mp hj
    obtain ⟨hpos,hmax⟩ := mem_Icc.mp hj
    have hi : 1 ≤ i := by
      by_contra! h
      rw [show i = 0 by omega, mul_zero] at hpos
      omega
    exact ⟨i,mem_filter.mpr ⟨mem_Icc.mpr
      ⟨hi,(Nat.le_mul_of_pos_left i hd).trans hmax⟩,hmax⟩,rfl⟩
  · intro i _
    rfl

theorem A_compress (hd : 1 ≤ d)
    (cut : ∀ i, N < i → x i = 0) (supp : ∀ i, ¬ d ∣ i → x i = 0) :
    A N x = A N (compress d x) := sum_compress hd x cut supp

theorem E3_compress (hd : 1 ≤ d)
    (cut : ∀ i, N < i → x i = 0) (supp : ∀ i, ¬ d ∣ i → x i = 0) :
    E3 N x = (d:ℝ)^3 * E3 N (compress d x) := by
  unfold E3
  rw [sum_compress hd _ (fun i hi => by simp [cut i hi]) (fun i hi => by simp [supp i hi]),
    mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.cast_mul,compress,mul_pow,mul_assoc]

theorem C_compress (hd : 1 ≤ d)
    (cut : ∀ i, N < i → x i = 0) (supp : ∀ i, ¬ d ∣ i → x i = 0) :
    C N x = (d:ℝ)^3 * C N (compress d x) := by
  unfold C
  rw [sum_compress hd _ (fun i hi => by simp [cut i hi]) (fun i hi => by simp [supp i hi]),
    mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_compress hd _ (fun j hj => by simp [cut j hj]) (fun j hj => by simp [supp j hj]),
    mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [Nat.cast_mul,compress,Nat.mul_add]
  ring

theorem deficit_compress (hd : 1 ≤ d)
    (cut : ∀ i, N < i → x i = 0) (supp : ∀ i, ¬ d ∣ i → x i = 0) :
    2 * A N x * E3 N x - C N x =
      (d:ℝ)^3 * (2 * A N (compress d x) * E3 N (compress d x) - C N (compress d x)) := by
  rw [A_compress hd cut supp, E3_compress hd cut supp, C_compress hd cut supp]
  ring

/-- The quantitative signed variation bound after compression. -/
theorem dilate_variation_bound (hd : 1 ≤ d)
    (cut : ∀ i, N < i → x i = 0) (supp : ∀ i, ¬ d ∣ i → x i = 0) :
    (d:ℝ)^3 * (3/20 * totalDrops N (compress d x) ^ 3 -
       18 * (3 * totalDrops N (compress d x) ^ 2 * totalRises N (compress d x) +
         totalRises N (compress d x) ^ 3)) ≤ 2 * A N x * E3 N x - C N x := by
  rw [deficit_compress hd cut supp]
  exact mul_le_mul_of_nonneg_left (variation_bound _ _ (compress_cut hd cut)) (by positivity)

/-- The factor 2 for sequences on multiples of d, with the variation
criterion tested on x(d), x(2d), ... . -/
theorem dilate_variation (hd : 1 ≤ d)
    (cut : ∀ i, N < i → x i = 0) (supp : ∀ i, ¬ d ∣ i → x i = 0)
    (cond : 400 * totalRises N (compress d x) ≤ totalDrops N (compress d x)) :
    C N x ≤ 2 * A N x * E3 N x := by
  rw [← sub_nonneg, deficit_compress hd cut supp]
  exact mul_nonneg (by positivity)
    (sub_nonneg.mpr (critical_variation _ _ (compress_cut hd cut) cond))

/-- The factor 2 when the compressed critical profile is nonincreasing. -/
theorem dilate_monotone (hd : 1 ≤ d)
    (cut : ∀ i, N < i → x i = 0) (supp : ∀ i, ¬ d ∣ i → x i = 0)
    (decr : ∀ n : ℕ, 1 ≤ n → n ≤ N →
       ((n+1:ℕ):ℝ) ^ (5/3:ℝ) * x (d*(n+1)) ≤ (n:ℝ) ^ (5/3:ℝ) * x (d*n)) :
    C N x ≤ 2 * A N x * E3 N x := by
  rw [← sub_nonneg, deficit_compress hd cut supp]
  exact mul_nonneg (by positivity)
    (sub_nonneg.mpr (critical_monotone _ _ (compress_cut hd cut) decr))

end Peng.Critical
