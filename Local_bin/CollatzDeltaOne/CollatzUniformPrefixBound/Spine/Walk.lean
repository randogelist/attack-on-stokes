import CollatzUniformPrefixBound.Spine.Block

/-! Prefixes of words extended by zero. A path reveals the last
two bits of the Fourier recursion first. -/
noncomputable section
namespace CollatzUniformPrefixBound
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000

def bitAt {N : ℕ} (w : Word N) (k : ℕ) : ℕ :=
  if hk : k < N then (w ⟨k,hk⟩).toNat else 0

def ones {N : ℕ} (w : Word N) (k : ℕ) : ℕ :=
  ∑ d ∈ range k, bitAt w d

def pc {N : ℕ} (w : Word N) (k : ℕ) : ℕ :=
  bitAt w (2*k) + bitAt w (2*k+1)

theorem bitAt_le_one {N : ℕ} (w : Word N) (k : ℕ) : bitAt w k ≤ 1 := by
  by_cases hk : k < N
  · rw [bitAt, dif_pos hk]
    cases w ⟨k,hk⟩ <;> decide
  · rw [bitAt, dif_neg hk]
    decide

theorem pc_le_two {N : ℕ} (w : Word N) (k : ℕ) : pc w k ≤ 2 :=
  Nat.add_le_add (bitAt_le_one w (2*k)) (bitAt_le_one w (2*k+1))

@[simp] theorem ones_zero {N : ℕ} (w : Word N) : ones w 0 = 0 := by
  simp [ones]

theorem ones_succ {N : ℕ} (w : Word N) (k : ℕ) :
    ones w (k+1) = ones w k + bitAt w k := sum_range_succ _ _

theorem ones_mono {N : ℕ} (w : Word N) : Monotone (ones w) := by
  intro i j hij
  exact sum_le_sum_of_subset_of_nonneg (range_mono hij) (fun _ _ _ => Nat.zero_le _)

theorem sum_pc {N : ℕ} (w : Word N) (k : ℕ) :
    ∑ d ∈ range k, pc w d = ones w (2*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, Nat.mul_succ, ones_succ w (2*k+1), ones_succ, pc]
    omega

theorem bitAt_head {N : ℕ} (b : Bool) (w : Word N) :
    bitAt (firstBit N (b,w)) 0 = b.toNat := by
  rw [bitAt, dif_pos (Nat.succ_pos N)]
  exact congrArg Bool.toNat (congrArg Prod.fst ((firstBit N).symm_apply_apply (b,w)))

theorem bitAt_tail {N : ℕ} (b : Bool) (w : Word N) (k : ℕ) :
    bitAt (firstBit N (b,w)) (k+1) = bitAt w k := by
  by_cases hk : k < N
  · rw [bitAt, dif_pos (Nat.succ_lt_succ hk), bitAt, dif_pos hk]
    have he : Fin.tail (firstBit N (b,w)) = w :=
      congrArg Prod.snd ((firstBit N).symm_apply_apply (b,w))
    exact congrArg Bool.toNat (congrFun he ⟨k,hk⟩)
  · rw [bitAt, dif_neg (by omega : ¬ k+1 < N+1), bitAt, dif_neg hk]

theorem ones_head {N : ℕ} (b : Bool) (w : Word N) (k : ℕ) :
    ones (firstBit N (b,w)) (k+1) = ones w k + b.toNat := by
  unfold ones
  rw [sum_range_succ']
  simp only [bitAt_head, bitAt_tail]

theorem ones_eq_wt {N : ℕ} (w : Word N) : ones w N = wt w := by
  induction N with
  | zero => simp [wt]
  | succ N ih =>
    obtain ⟨⟨b,v⟩,rfl⟩ := (firstBit N).surjective w
    rw [ones_head, ih, wt_head]

theorem ones_le_wt {N : ℕ} (w : Word N) {k : ℕ} (hk : k ≤ N) :
    ones w k ≤ wt w := (ones_mono w hk).trans_eq (ones_eq_wt w)

def pairCons {N : ℕ} (a b : Bool) (w : Word N) : Word (N+2) :=
  firstBit (N+1) (a, firstBit N (b,w))

theorem wt_pairCons {N : ℕ} (a b : Bool) (w : Word N) :
    wt (pairCons a b w) = a.toNat + b.toNat + wt w := by
  rw [pairCons, wt_head, wt_head]
  omega

theorem ones_pairCons {N : ℕ} (a b : Bool) (w : Word N) (k : ℕ) :
    ones (pairCons a b w) (k+2) = a.toNat + b.toNat + ones w k := by
  rw [pairCons, ones_head, ones_head]
  omega

theorem pc_head {N : ℕ} (a b : Bool) (w : Word N) :
    pc (pairCons a b w) 0 = a.toNat + b.toNat := by
  simp only [pc, pairCons, mul_zero, bitAt_head, bitAt_tail]

theorem pc_tail {N : ℕ} (a b : Bool) (w : Word N) (k : ℕ) :
    pc (pairCons a b w) (k+1) = pc w k := by
  have hs (r : ℕ) : bitAt (pairCons a b w) (r+2) = bitAt w r := by
    change bitAt (pairCons a b w) ((r+1)+1) = bitAt w r
    rw [pairCons, bitAt_tail, bitAt_tail]
  rw [pc, Nat.mul_succ]
  change bitAt (pairCons a b w) (2*k+2) + bitAt (pairCons a b w) (2*k+1+2) = pc w k
  rw [hs, hs] <;> rfl

theorem sum_pairs {A : Type} [AddCommMonoid A] (N : ℕ) (f : Word (N+2) → A) :
    (∑ w, f w) = ∑ w : Word N,
      (f (pairCons false false w) + f (pairCons true false w) +
       f (pairCons false true w) + f (pairCons true true w)) := by
  rw [sum_cons (N+1), sum_cons N]
  refine sum_congr rfl ?_
  intro w _
  simp only [pairCons, add_assoc]

end CollatzUniformPrefixBound
end
