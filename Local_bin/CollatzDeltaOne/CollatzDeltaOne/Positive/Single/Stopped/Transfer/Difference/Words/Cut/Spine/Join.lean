import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words.Cut.Spine.RowsAt

/-!
Prepending inverse bits to an existing word preserves all earlier pair
tests. For the later tests, only the previous length and count matter.
The sum over a fixed horizon is then exactly a sum over blocks.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words
open Finset CollatzUniformPrefixBound CollatzDeltaOne.Positive.Single.Steering
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

def attachWord : {d ℓ : ℕ} → Word d → Word ℓ → Word (ℓ+d)
  | 0, _, _, v => v
  | d+1, ℓ, u, v => firstBit (ℓ+d) (u 0, attachWord (Fin.tail u) v)

theorem attach_cons {ℓ d : ℕ} (b : Bool) (u : Word d) (v : Word ℓ) :
    attachWord (firstBit d (b,u)) v = firstBit (ℓ+d) (b,attachWord u v) := by
  have he : (firstBit d (b,u)) 0 = b ∧ Fin.tail (firstBit d (b,u)) = u :=
    ⟨congrArg Prod.fst ((firstBit d).symm_apply_apply (b,u)),
     congrArg Prod.snd ((firstBit d).symm_apply_apply (b,u))⟩
  rw [attachWord,he.1,he.2]

variable {ℓ d : ℕ}

theorem attach_wt (u : Word d) (v : Word ℓ) :
    wt (attachWord u v) = wt u + wt v := by
  induction d with
  | zero => simp only [attachWord,wt,Nat.zero_add]
  | succ d ih =>
    obtain ⟨⟨b,w⟩,rfl⟩ := (firstBit d).surjective u
    rw [attach_cons,wt_head,wt_head,ih w]
    omega

theorem attach_offset (u : Word d) (v : Word ℓ) :
    offset (attachWord u v) = 2^d * offset v + 3^wt v * offset u := by
  induction d with
  | zero => simp only [attachWord,offset,pow_zero,one_mul,mul_zero,add_zero]
  | succ d ih =>
    obtain ⟨⟨b,w⟩,rfl⟩ := (firstBit d).surjective u
    rw [attach_cons,offset_head,offset_head,attach_wt,ih w,pow_succ (2:ℕ) d,pow_add (3:ℕ)]
    ring

theorem attach_before (u : Word d) (v : Word ℓ) {k : ℕ} (hk : k ≤ ℓ) :
    suffixOnes (attachWord u v) k = suffixOnes v k := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨⟨b,w⟩,rfl⟩ := (firstBit d).surjective u
    rw [attach_cons, suffixOnes_head b _ (by omega : k ≤ ℓ+d)]
    exact ih w

private theorem attach_ones (u : Word d) (v : Word ℓ) {k : ℕ} (hk : k ≤ d) :
    ones (attachWord u v) k = ones u k := by
  induction d generalizing k with
  | zero => simp only [show k = 0 by omega,ones_zero]
  | succ d ih =>
    obtain ⟨⟨b,w⟩,rfl⟩ := (firstBit d).surjective u
    cases k with
    | zero => rw [ones_zero,ones_zero]
    | succ k =>
      have hw : ones (attachWord w v) k = ones w k := by
        apply ih
        exact Nat.le_of_succ_le_succ hk
      rw [attach_cons,ones_head,ones_head,hw]

theorem attach_after (u : Word d) (v : Word ℓ) {k : ℕ} (hk : ℓ ≤ k) :
    suffixOnes (attachWord u v) k = wt v + suffixOnes u (k-ℓ) := by
  unfold suffixOnes
  rw [show ℓ+d-k = d-(k-ℓ) by omega,attach_ones u v (Nat.sub_le d (k-ℓ)),attach_wt]
  have hw := ones_le_wt u (Nat.sub_le d (k-ℓ))
  omega

theorem attach_safe (u : Word d) (v : Word ℓ) :
    PairSafe (attachWord u v) ↔ PairSafe v ∧ afterPairs ℓ (wt v) u := by
  constructor
  · intro h
    constructor
    · intro i hi
      rw [← attach_before u v hi]
      exact h i (by omega)
    · intro i hl hu
      rw [← attach_after u v hl.le]
      exact h i hu
  · rintro ⟨hv,hu⟩ i hi
    by_cases hk : 2*i ≤ ℓ
    · rw [attach_before u v hk]
      exact hv i hk
    · have hl : ℓ < 2*i := lt_of_not_ge hk
      rw [attach_after u v hl.le]
      exact hu i hl hi

theorem attach_split {a b : ℕ} {M : Type} [AddCommMonoid M] (f : Word (a+b) → M) :
    (∑ w, f w) = ∑ u : Word a, ∑ v : Word b, f (attachWord v u) := by
  induction b with
  | zero => simp [attachWord,Word,Fintype.card_fun]
  | succ b ih =>
    rw [CollatzUniformPrefixBound.sum_cons (a+b)]
    rw [ih (fun w => f (firstBit (a+b) (false,w)) + f (firstBit (a+b) (true,w)))]
    refine sum_congr rfl fun u _ => ?_
    rw [CollatzUniformPrefixBound.sum_cons b]
    simp only [attach_cons]

/-- The order of summation matches the two blocks in rawDensity. -/
theorem attach_blocks {h n : ℕ} (f : Word (ℓ+h+n+d) → ℝ) :
    (∑ x, f x) = ∑ z : Word ℓ, ∑ u : Word n, ∑ v : Word h, ∑ w : Word d,
      f (attachWord w (attachWord u (attachWord v z))) := by
  rw [attach_split (a := ℓ+h+n) (b := d),attach_split (a := ℓ+h) (b := n),
    attach_split (a := ℓ) (b := h)]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]

theorem attach_row_offset {h n : ℕ} (z : Word ℓ) (u : Word n) (v : Word h) (w : Word d) :
    offset (attachWord w (attachWord u (attachWord v z))) =
      2^(d+(n+h)) * offset z + 3^wt z *
        (2^d * jointCode u v + 3^(wt u+wt v) * offset w) := by
  simp only [attach_offset,attach_wt,jointCode,pow_add]
  ring

variable {r t : ℕ}

theorem attach_row_safe (z : Word ℓ) (u : Word (rowN r t ℓ)) (v : Word (2*earlyPairs r))
    (w : Word d) (hz : wt z = 805*r/1000) :
    PairSafe (attachWord w (attachWord u (attachWord v z))) ↔
      PairSafe z ∧ allow r t ℓ u v ∧
        afterPairs (origin r t ℓ) (805*r/1000 + (wt u + wt v)) w := by
  have hl : ℓ + 2*earlyPairs r + rowN r t ℓ = origin r t ℓ := by
    unfold origin rowBits
    omega
  have hc : wt u + (805*r/1000 + wt v) = 805*r/1000 + (wt u + wt v) := by omega
  rw [attach_safe,attach_safe,attach_safe]
  simp only [attach_wt,hz,hl]
  rw [Nat.add_comm (wt v) (805*r/1000),hc]
  simp only [allow,and_assoc]

theorem attach_row_pay (A : Aligned r t ℓ) (z : Word ℓ) (u : Word (rowN r t ℓ))
    (v : Word (2*earlyPairs r)) (w : Word d) (hs : PairSafe z) (hz : wt z = 805*r/1000) :
    earlyPay r t ℓ u v * tailPay r t ℓ d
      (countKey (n := rowN r t ℓ) (h := 2*earlyPairs r) A.fits u v) w =
      if PairSafe (attachWord w (attachWord u (attachWord v z))) then
        1 / 2^(d + rowBits r t ℓ) else 0 := by
  simp only [earlyPay,tailPay,continuedLaw,countKey,attach_row_safe z u v w hz,hs,true_and]
  by_cases ha : allow r t ℓ u v
  · simp only [ha,if_true,true_and]
    by_cases hw : afterPairs (origin r t ℓ) (805*r/1000 + (wt u + wt v)) w
    · rw [if_pos hw,if_pos hw,pow_add]
      field_simp <;> ring
    · rw [if_neg hw,if_neg hw,mul_zero]
  · simp [ha]

#print axioms attach_split
#print axioms attach_safe
#print axioms attach_blocks
#print axioms attach_row_offset
#print axioms attach_row_pay
end CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words
end
