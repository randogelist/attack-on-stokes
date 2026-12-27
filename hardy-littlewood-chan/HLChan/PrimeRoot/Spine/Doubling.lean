import HLChan.PrimeRoot.Spine.Directed

/-! Explicit doubling graph on a power of two vertices. Each endpoint pair
is encoded by exactly one integer below M². Only upward increments enter. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.PrimeRoot

def BlockPeriodic (M : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ a b : ℕ, f (a * M + b) = f b

def edgeSquare (f : ℕ → ℝ) (x : ℕ) : ℝ :=
  (max (f x - f (x / 2)) 0) ^ 2

def edgeSum (M : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ x ∈ Finset.range (2 * M), edgeSquare f x

def upperPairs (M : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, (max (f b - f a) 0) ^ 2

private theorem sum_blocks (A B : ℕ) (g : ℕ → ℝ) :
    (∑ x ∈ Finset.range (A * B), g x) =
    ∑ a ∈ Finset.range A, ∑ b ∈ Finset.range B, g (a * B + b) := by
  induction A with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private theorem block_index {a b d : ℕ} (hb : b < d) : (a * d + b) / d = a := by
  have hd : 0 < d := by omega
  apply le_antisymm
  · have hl : (a * d + b) / d < a + 1 := by
      apply (Nat.div_lt_iff_lt_mul hd).mpr
      rw [add_mul, one_mul]
      omega
    omega
  · exact (Nat.le_div_iff_mul_le hd).mpr (Nat.le_add_right _ _)

private theorem repeat_sum {M : ℕ} {g : ℕ → ℝ} (hg : BlockPeriodic M g) (A : ℕ) :
    (∑ x ∈ Finset.range (A * M), g x) =
    (A : ℝ) * ∑ x ∈ Finset.range M, g x := by
  rw [sum_blocks]
  have h : ∀ a b, g (a * M + b) = g b := hg
  simp only [h, Finset.sum_const, nsmul_eq_mul, Finset.card_range]

private theorem quotient_sum (A d : ℕ) (g : ℕ → ℝ) :
    (∑ x ∈ Finset.range (A * d), g (x / d)) =
    (d : ℝ) * ∑ x ∈ Finset.range A, g x := by
  rw [sum_blocks, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro a _
  calc
    _ = ∑ _b ∈ Finset.range d, g a := by
      refine Finset.sum_congr rfl ?_
      intro b hb
      rw [block_index (Finset.mem_range.mp hb)]
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem edge_periodic {M : ℕ} {f : ℕ → ℝ} (hf : BlockPeriodic M f) :
    BlockPeriodic (2 * M) (edgeSquare f) := by
  intro a b
  have hd : (a * (2 * M) + b) / 2 = a * M + b / 2 := by
    rw [show a * (2 * M) = 2 * (a * M) by ring]
    omega
  rw [edgeSquare, edgeSquare, hd, hf a (b / 2),
    show a * (2 * M) = (a * 2) * M by ring, hf (a * 2) b]

theorem level_traffic {M L i : ℕ} {f : ℕ → ℝ} (hf : BlockPeriodic M f)
    (hM : M = 2 ^ L) (hi : i < L) :
    (∑ x ∈ Finset.range (M * M), edgeSquare f (x / 2 ^ i)) =
    (M : ℝ) / 2 * edgeSum M f := by
  let d : ℕ := 2 ^ i
  let a : ℕ := 2 ^ (L - (i + 1))
  have he : d * a * 2 = M := by
    unfold d a
    rw [← pow_add, ← pow_succ, show i + (L - (i + 1)) + 1 = L by omega, ← hM]
  have hb : M * M = a * (2 * M) * d := by
    calc
      _ = (d * a * 2) * M := congrArg (fun z => z * M) he.symm
      _ = _ := by ring
  have hc : (d : ℝ) * (a : ℝ) * 2 = (M : ℝ) := by exact_mod_cast he
  rw [hb, quotient_sum (a * (2 * M)) d (edgeSquare f), repeat_sum (edge_periodic hf)]
  unfold edgeSum
  rw [← mul_assoc, show (d : ℝ) * (a : ℝ) = (M : ℝ) / 2 by linarith only [hc]]

theorem dyadic_path (f : ℕ → ℝ) (x L : ℕ) :
    (max (f x - f (x / 2 ^ L)) 0) ^ 2 ≤
    (L : ℝ) * ∑ i ∈ Finset.range L, edgeSquare f (x / 2 ^ i) := by
  have h := path_increase (fun i => -f (x / 2 ^ i)) L
  simp only [pow_zero, Nat.div_one, neg_sub_neg] at h
  refine h.trans (le_of_eq ?_)
  refine congrArg (fun y : ℝ => (L : ℝ) * y) (Finset.sum_congr rfl ?_)
  intro i _
  rw [edgeSquare, Nat.div_div_eq_div_mul, pow_succ (2 : ℕ) i]

theorem doubling_comparison {M L : ℕ} {f : ℕ → ℝ}
    (hf : BlockPeriodic M f) (hM : M = 2 ^ L) :
    upperPairs M f ≤ (L : ℝ) ^ 2 * ((M : ℝ) / 2) * edgeSum M f := by
  calc
    _ = ∑ x ∈ Finset.range (M * M), (max (f x - f (x / 2 ^ L)) 0) ^ 2 := by
      rw [← hM, sum_blocks, upperPairs]
      refine Finset.sum_congr rfl ?_
      intro a _
      refine Finset.sum_congr rfl ?_
      intro b hb
      rw [hf a b, block_index (Finset.mem_range.mp hb)]
    _ ≤ ∑ x ∈ Finset.range (M * M),
        (L : ℝ) * ∑ i ∈ Finset.range L, edgeSquare f (x / 2 ^ i) :=
      Finset.sum_le_sum fun x _ => dyadic_path f x L
    _ = (L : ℝ) * ∑ _i ∈ Finset.range L, (M : ℝ) / 2 * edgeSum M f := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      refine congrArg (fun y : ℝ => (L : ℝ) * y) (Finset.sum_congr rfl ?_)
      exact fun _ hi => level_traffic hf hM (Finset.mem_range.mp hi)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- The opposite direction works with any scalar comparison value. -/
theorem edgeSum_le {M : ℕ} {f : ℕ → ℝ} (hf : BlockPeriodic M f) (c : ℝ) :
    edgeSum M f ≤ 8 * ∑ i ∈ Finset.range M, (f i - c) ^ 2 := by
  let g (i : ℕ) := (f i - c) ^ 2
  have hg : BlockPeriodic M g := by
    intro a b
    unfold g
    rw [hf a b]
  have hs : (∑ x ∈ Finset.range (2 * M), g (x / 2)) =
      (2 : ℝ) * ∑ a ∈ Finset.range M, g a := by
    rw [Nat.mul_comm 2 M, quotient_sum, Nat.cast_ofNat]
  calc
    _ ≤ ∑ x ∈ Finset.range (2 * M), (2 * g x + 2 * g (x / 2)) := by
      refine Finset.sum_le_sum ?_
      intro x _
      unfold edgeSquare g
      rcases le_total (f x - f (x / 2)) 0 with h | h
      · rw [max_eq_right h, zero_pow (by decide : 2 ≠ 0)]
        positivity
      · rw [max_eq_left h]
        nlinarith only [sq_nonneg ((f x - c) + (f (x / 2) - c))]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs, repeat_sum hg]
      change _ = 8 * ∑ i ∈ Finset.range M, g i
      push_cast
      ring

theorem upperPairs_eq {M : ℕ} (f : ℕ → ℝ) (c : ℝ)
    (hc : (∑ i ∈ Finset.range M, (f i - c)) = 0) :
    upperPairs M f = (M : ℝ) * ∑ i ∈ Finset.range M, (f i - c) ^ 2 := by
  let g (i : ℕ) := f i - c
  have hz : (∑ i ∈ Finset.range M, g i) = 0 := hc
  have inner (a : ℕ) :
      (∑ b ∈ Finset.range M, (f b - f a) ^ 2) =
        (∑ b ∈ Finset.range M, g b ^ 2) + (M : ℝ) * g a ^ 2 := by
    calc
      _ = ∑ b ∈ Finset.range M, (g b ^ 2 + g a ^ 2 - (2 * g a) * g b) := by
        refine Finset.sum_congr rfl ?_
        intro b _
        unfold g
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hz,
          mul_zero, sub_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  let p (a b : ℕ) := (max (f b - f a) 0) ^ 2
  have hs : (∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, p b a) = upperPairs M f :=
    Finset.sum_comm
  have he : 2 * upperPairs M f =
      ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, (f b - f a) ^ 2 := by
    rw [two_mul]
    calc
      _ = ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, (p a b + p b a) := by
        simp only [Finset.sum_add_distrib]
        rw [hs] <;> rfl
      _ = _ := by
        refine Finset.sum_congr rfl ?_
        intro a _
        refine Finset.sum_congr rfl ?_
        intro b _
        unfold p
        rcases le_total (f a) (f b) with h | h
        · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
          ring
        · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
          ring
  have hd : (∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, (f b - f a) ^ 2) =
      2 * ((M : ℝ) * ∑ i ∈ Finset.range M, (f i - c) ^ 2) := by
    simp only [inner, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
    unfold g
    ring
  linarith only [he, hd]

/-- The first two-shift test has three scores, padded to four by repeating a. -/
theorem four_score_sum {f : ℕ → ℝ} (hf : BlockPeriodic 4 f) (h3 : f 3 = f 0) :
    edgeSum 4 f =
      (f 0 - f 1) ^ 2 + (f 1 - f 2) ^ 2 + (f 0 - f 2) ^ 2 := by
  have h4 : f 4 = f 0 := hf 1 0
  have h5 : f 5 = f 1 := hf 1 1
  have h6 : f 6 = f 2 := hf 1 2
  have h7 : f 7 = f 0 := (hf 1 3).trans h3
  have hs (a b : ℝ) :
      (a - b) ^ 2 = (max (a - b) 0) ^ 2 + (max (b - a) 0) ^ 2 := by
    rcases le_total a b with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      ring
  rw [hs (f 0) (f 1), hs (f 1) (f 2), hs (f 0) (f 2)]
  change (∑ x ∈ Finset.range 8, edgeSquare f x) = _
  norm_num [Finset.sum_range_succ, edgeSquare, h3, h4, h5, h6, h7] <;> ring

end MasterPackage.HardyLittlewood.PrimeRoot
