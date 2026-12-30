import CollatzReciprocal20.Spine.QuotaState
import CollatzReciprocal20.Spine.CarryStep

/-! A shortfall gives a choice among disjoint windows. The list
of candidate starts is fixed before a word is drawn. -/

namespace CollatzRS20
open Finset
set_option maxHeartbeats 1800000

private theorem quiet_window (f : ℕ → ℕ) (d M B : ℕ) (hd : M * B ≤ d)
    (hs : (∑ j ∈ range d, f j) < M) :
    ∃ i < M, ∀ j < B, f (i*B+j) = 0 := by
  induction M generalizing f d with
  | zero => omega
  | succ M ih =>
    rw [Nat.succ_mul] at hd
    by_cases h : ∀ j < B, f j = 0
    · exact ⟨0, Nat.succ_pos _, by simpa using h⟩
    push Not at h
    obtain ⟨k,hk,hv⟩ := h
    have hh : 0 < ∑ j ∈ range B, f j :=
      lt_of_lt_of_le (Nat.pos_of_ne_zero hv)
        (single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_range.mpr hk))
    have ht : (∑ j ∈ range (d-B), f (B+j)) < M := by
      have he := sum_range_add f B (d-B)
      rw [Nat.add_sub_of_le (by omega : B ≤ d)] at he
      omega
    obtain ⟨i,hi,hu⟩ := ih (fun j => f (B+j)) (d-B) (by omega) ht
    refine ⟨i+1,by omega,?_⟩
    intro j hj
    rw [Nat.succ_mul, show i*B+B+j = B+(i*B+j) by omega]
    exact hu j hj

def pathPhase (D a d : ℕ) (w : BWord (2*d)) (j : ℕ) : ℤ :=
  centered D a (quotaState d (d,1) w j)

def pathCarry (D a d : ℕ) (w : BWord (2*d)) (j : ℕ) : ℤ :=
  phaseCarry D a (d-j-2) (quotaState d (d,1) w j).2 (quotaPairAt d w j)

private theorem path_pair (d : ℕ) (w : BWord (2*d)) (j : ℕ) (hj : j+1 < d) :
    quotaState d (d,1) w j = (d-j-2+2, (quotaState d (d,1) w j).2) := by
  rw [quotaState_formula d _ w j (by omega)]
  simp only [Nat.sub_add_cancel (by omega : 2 ≤ d-j)]

theorem path_recurrence {D : ℕ} [NeZero D] (a d : ℕ) (w : BWord (2*d))
    (j : ℕ) (hj : j+1 < d) :
    4 * pathPhase D a d w (j+1) =
      (3:ℤ)^(quotaPairAt d w j).val * pathPhase D a d w j +
        (D:ℤ) * pathCarry D a d w j := by
  unfold pathPhase
  rw [quotaState_step d _ w j (by omega), path_pair d w j hj,
    mul_comm (D:ℤ)]
  exact centered_step_carry a (d-j-2) (quotaState d (d,1) w j).2 (quotaPairAt d w j)

theorem path_carry_small {D : ℕ} [NeZero D] (a d : ℕ) (w : BWord (2*d))
    (j : ℕ) (hj : j+1 < d)
    (h₁ : middleHit D a (quotaState d (d,1) w j) = 0)
    (h₂ : middleHit D a (quotaState d (d,1) w (j+1)) = 0) :
    pathCarry D a d w j = 0 := by
  rw [quotaState_step d _ w j (by omega)] at h₂
  rw [path_pair d w j hj] at h₁ h₂
  exact phaseCarry_zero a (d-j-2) (quotaState d (d,1) w j).2 (quotaPairAt d w j) h₁ h₂

theorem quiet_carries {D : ℕ} [NeZero D] (a d M L : ℕ) (w : BWord (2*d))
    (hd : M * (L+1) ≤ d) (hs : quotaHits D a d (d,1) w < M) :
    ∃ i < M, ∀ j < L, pathCarry D a d w (i*(L+1)+j) = 0 := by
  let f := fun j => middleHit D a (quotaState d (d,1) w j)
  have hh : (∑ j ∈ range d, f j) < M := by
    rw [← Fin.sum_univ_eq_sum_range f d]
    rw [quotaHits_sum] at hs
    exact hs
  obtain ⟨i,hi,hu⟩ := quiet_window f d M (L+1) hd hh
  have he := (Nat.mul_le_mul_right (L+1) hi).trans hd
  rw [Nat.succ_mul] at he
  refine ⟨i,hi,?_⟩
  intro j hj
  refine path_carry_small (D := D) a d w (i*(L+1)+j) (by omega) ?_ ?_
  · exact hu j (by omega)
  · rw [Nat.add_assoc]
    exact hu (j+1) (by omega)

def windowWords (D a d M L i : ℕ) : Finset (BWord (2*d)) :=
  univ.filter (fun w => quotaHits D a d (d,1) w < M ∧
    ∀ j ∈ range L, pathCarry D a d w (i*(L+1)+j) = 0)

theorem shortCount_windows (r a M L : ℕ) (hd : M*(L+1) ≤ 9*r/10) :
    shortCount r a M ≤ ∑ i ∈ range M, (windowWords (3*3^r) a (9*r/10) M L i).card := by
  rw [shortCount_eq_card]
  let W := windowWords (3*3^r) a (9*r/10) M L
  refine le_trans (b := ((range M).biUnion W).card) (card_le_card ?_) ?_
  · intro w hw
    have hs := (mem_filter.mp hw).2
    obtain ⟨i,hi,hu⟩ := quiet_carries a _ M L w hd hs
    exact mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_filter.mpr
      ⟨mem_univ _,hs,fun j hj => hu j (mem_range.mp hj)⟩⟩
  · apply Finset.card_biUnion_le

end CollatzRS20
