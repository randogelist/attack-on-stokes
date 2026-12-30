import CollatzReciprocal20.Spine.Quota
import CollatzReciprocal20.Spine.Pair
import CollatzReciprocal20.Spine.Block

/-! A scan on the three possible pair counts. Its probability weights
are 1/4, 1/2, 1/4. The phase is evaluated before seeing the next count. -/

namespace CollatzRS20
open Finset
set_option maxHeartbeats 8000000
variable {D : ℕ} [NeZero D]

noncomputable def pairProbability (_ : ℕ × ℕ) (b : Fin 3) : ℝ :=
  if b = 1 then 1/2 else 1/4

noncomputable def pairWeight (k : ZMod D) (x : ℕ × ℕ) (b : Fin 3) : ℝ :=
  if b = 1 then ‖1 + pairPhase (2*(x.1-1)) x.2 k‖ / 4 else 1/4

noncomputable def pairMass (k : ZMod D) (r m a : ℕ) : ℝ :=
  ∑ j ∈ range (r+1), ‖ZMod.dft (wordLaw m j a) k‖

private theorem shift_sum_le (i r : ℕ) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    (∑ j ∈ range (r+1), if i ≤ j then f (j-i) else 0) ≤ ∑ j ∈ range (r+1), f j := by
  let s := (range (r+1)).filter (fun j => i ≤ j)
  have hi : Set.InjOn (fun j : ℕ => j-i) (↑s : Set ℕ) := by
    intro x hx y hy he
    have hxi := (mem_filter.mp hx).2
    have hyi := (mem_filter.mp hy).2
    change x-i = y-i at he
    omega
  have hs : s.image (fun j => j-i) ⊆ range (r+1) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr ((Nat.sub_le j i).trans_lt (mem_range.mp (mem_filter.mp hj).1))
  rw [← sum_filter]
  calc
    _ = ∑ j ∈ s.image (fun z => z-i), f j := by rw [sum_image hi]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => hf j)

theorem pairMass_step (k : ZMod D) (r m a : ℕ) :
    pairMass k r (2+m) a ≤ pairMass k r m a +
      pairMass k r m (a*3) * ‖1 + pairPhase m a k‖ + pairMass k r m (a*9) := by
  unfold pairMass
  refine (sum_le_sum (s := range (r+1)) (fun j _ => wordLaw_pair_norm m j a k)).trans ?_
  rw [sum_add_distrib, sum_add_distrib]
  refine add_le_add (add_le_add le_rfl ?_) ?_
  · rw [sum_mul]
    exact shift_sum_le 1 r (fun j => ‖ZMod.dft (wordLaw m j (a*3)) k‖ *
      ‖1 + pairPhase m a k‖) (fun _ => by positivity)
  · exact shift_sum_le 2 r (fun j => ‖ZMod.dft (wordLaw m j (a*9)) k‖)
      (fun _ => norm_nonneg _)

private theorem pairMass_base (k : ZMod D) (r a : ℕ) : pairMass k r 0 a ≤ 1 := by
  have he (j : ℕ) (hj : j ≠ 0) : ZMod.dft (wordLaw 0 j a) k = 0 := by
    rw [wordLaw_dft]
    simp [prefixLevel, wordOnes, Ne.symm hj]
  unfold pairMass
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos r))
      (fun j _ hj => by rw [he j hj, norm_zero])]
  simpa using wordLaw_dft_le 0 0 a k

theorem pairMass_scan (k : ZMod D) (hits : ℕ × ℕ → ℕ) (r d a M : ℕ) :
    pairMass k r (2*d) a ≤ 2^(2*d) *
      bxmScan pairNext (pairWeight k) hits (fun _ => 1) d M (d,a) := by
  induction d generalizing a M with
  | zero => simpa [bxmScan] using pairMass_base k r a
  | succ d ih =>
    let L := M - hits (d+1,a)
    rw [show 2*(d+1) = 2+2*d by omega]
    refine (pairMass_step k r (2*d) a).trans ?_
    refine (add_le_add (add_le_add (ih a L)
      (mul_le_mul_of_nonneg_right (ih (a*3) L) (norm_nonneg _))) (ih (a*9) L)).trans ?_
    rw [bxmScan, Fin.sum_univ_three, pow_add (2:ℝ) 2 (2*d)]
    simp only [pairWeight, pairNext, show (0 : Fin 3).val = 0 by rfl, show (1 : Fin 3).val = 1 by rfl,
      show (2 : Fin 3).val = 2 by rfl, Nat.add_sub_cancel, pow_zero, pow_one,
      Nat.mul_one, show (3:ℕ)^2 = 9 by decide, if_true, if_false,
      if_neg (by decide : (0 : Fin 3) ≠ 1), if_neg (by decide : (2 : Fin 3) ≠ 1), L]
    exact le_of_eq (by ring)

noncomputable def pairHits (θ : ℝ) (k : ZMod D) (x : ℕ × ℕ) : ℕ :=
  if (∑ b : Fin 3, pairWeight k x b) ≤ θ then 1 else 0

theorem pairWeight_le (k : ZMod D) (x : ℕ × ℕ) (b : Fin 3) :
    pairWeight k x b ≤ pairProbability x b := by
  unfold pairWeight pairProbability
  by_cases hb : b = 1
  · rw [if_pos hb, if_pos hb]
    have hn := norm_add_le (1:ℂ) (pairPhase (2*(x.1-1)) x.2 k)
    rw [pairPhase_norm, norm_one] at hn
    linarith
  · rw [if_neg hb, if_neg hb]

theorem pairWeight_total (θ : ℝ) (k : ZMod D) (x : ℕ × ℕ) :
    (∑ b : Fin 3, pairWeight k x b) ≤ θ ^ pairHits θ k x := by
  unfold pairHits
  split
  · rename_i h
    simpa using h
  · rw [pow_zero]
    refine (sum_le_sum (s := univ) (fun b _ => pairWeight_le k x b)).trans ?_
    rw [Fin.sum_univ_three]
    unfold pairProbability
    rw [if_neg (by decide : (0 : Fin 3) ≠ 1),
        if_pos (show (1 : Fin 3) = 1 from rfl),
        if_neg (by decide : (2 : Fin 3) ≠ 1)]
    norm_num

noncomputable def missProbability (r a M : ℕ) (θ : ℝ) : ℝ :=
  bxmScan pairNext pairProbability (pairHits θ (a : ZMod (3 * 3^r)))
    (fun j => if j = 0 then 0 else 1) (9*r/10) M (9*r/10,1)

/-- The only remaining input here is a lower-tail estimate on the
number of predictable large phases, without any specified decay rate. -/
def PairScarcity : Prop :=
  ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ M : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ R : ℕ, ∀ r > R, ∀ a : ℕ, ¬ 3 ∣ a → missProbability r a M θ ≤ ε

theorem pair_amp_le (r a M : ℕ) (θ : ℝ) (ht : 0 ≤ θ) (hu : θ ≤ 1) :
    (∑ i ∈ range (r+1), prefixAmp (pairLength r) r i a) ≤
      θ^M + missProbability r a M θ := by
  let k := (a : ZMod (3 * 3^r))
  let d := 9*r/10
  have hw (x : ℕ × ℕ) (b : Fin 3) : 0 ≤ pairWeight k x b := by
    unfold pairWeight
    split <;> positivity
  have hb := bxm_scan_bound pairNext (pairWeight k) pairProbability (pairHits θ k)
    θ ht hu hw (pairWeight_le k) (pairWeight_total θ k) d M (d,1)
  unfold prefixAmp pairLength
  rw [← sum_div]
  refine le_trans ?_ hb
  apply (div_le_iff₀ (by positivity)).mpr
  conv_rhs => rw [mul_comm]
  exact pairMass_scan k (pairHits θ k) r d 1 M

theorem block_of_scarcity (N : ℕ) (h : PairScarcity) : BlockContraction N := by
  obtain ⟨θ,ht,hu,hmiss⟩ := h
  let z := 1 / (2 * (20 : ℝ)^N)
  have hz : 0 < z/2 := by dsimp [z]; positivity
  obtain ⟨M,hM⟩ := exists_pow_lt_of_lt_one hz hu
  obtain ⟨R,hR⟩ := hmiss M (z/2) hz
  refine ⟨R,?_⟩
  intro r hr a ha
  refine (pair_amp_le r a M θ ht hu.le).trans ?_
  change θ^M + missProbability r a M θ ≤ z
  linarith only [hM,hR r hr a ha]

end CollatzRS20
