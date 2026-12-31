import CollatzMonks.R4.Spine.Power

namespace CollatzMonks.R4
open Filter

lemma odd_count (n N T : ℕ) (hn : 2*n ≤ N) : n ≤ A N + B T n := by
  classical
  let S := (Finset.range n).filter (fun i => Hit (2*i+1))
  let F := (Finset.range n).filter (fun i => ¬ Hit (2*i+1))
  have hs : S.card ≤ A N := by
    unfold A
    refine Finset.card_le_card_of_injOn (fun i => 2*i) ?_ ?_
    · intro i hi
      obtain ⟨hl,hh⟩ := Finset.mem_filter.mp (show i ∈ S from hi)
      have hiN : 2*i < N :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hl) (by decide : 0 < 2)) hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiN,hh⟩
    · intro i _ j _ he
      change 2*i = 2*j at he
      omega
  have hf : F.card ≤ B T n := by
    apply count_failed T n F
    intro i hi
    obtain ⟨hl,hh⟩ := Finset.mem_filter.mp hi
    refine ⟨?_,Finset.mem_range.mp hl⟩
    intro hp
    apply hh
    apply back
    rw [show C (2*i+1) = 2*P i by unfold C P; split <;> omega]
    apply back
    rw [even_step]
    exact hp
  have he : S.card + F.card = n := by
    have hd : Disjoint S F := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      exact (Finset.mem_filter.mp (show i ∈ F from hj)).2 (Finset.mem_filter.mp (show i ∈ S from hi)).2
    have he : S ∪ F = Finset.range n := by
      ext i
      by_cases h : Hit (2*i+1) <;> simp [S,F,h]
    rw [← Finset.card_union_of_disjoint hd, he, Finset.card_range]
  omega

def SmallBasin : Prop :=
  ∀ L : ℕ, ∃ N : ℕ, L ≤ N ∧ (A N)^20 ≤ 4^10 * N^11

theorem small_of_failure (hp : CX_ARITH_POWER) (hf : ¬ Collatz) : SmallBasin := by
  have hz : Tendsto CollatzDeltaOne.share atTop (nhds 0) := by
    by_contra h
    exact hf (of_sparse (sparse_of_relaxed h (relax hp)))
  obtain ⟨M,hm⟩ := eventually_atTop.1
    ((tendsto_order.1 hz).2 (1/8) (by norm_num))
  intro L
  obtain ⟨N,T,hn,hu⟩ := hp (L+M+8)
  have hn0 : 0 < N := by omega
  have ha : 8*A N < N := by
    have ht : (A N : ℝ) / N < 1/8 := by
      rw [R3.count_eq]
      exact hm N (by omega)
    have hlt := (div_lt_iff₀ (show (0:ℝ) < N by exact_mod_cast hn0)).mp ht
    have hreal : (8:ℝ)*A N < N := by linarith
    exact_mod_cast hreal
  have hb : N ≤ 4*B T N := by
    have hc := odd_count (N/2) N T (by omega)
    have hmono := B_mono T (show N/2 ≤ N by omega)
    omega
  refine ⟨N,by omega,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < N^10 by positivity)
  calc
    N^10 * (A N)^20 ≤ (4*B T N)^10 * (A N)^20 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb 10)
    _ = 4^10 * ((A N)^2*B T N)^10 := by ring
    _ ≤ 4^10 * N^21 := Nat.mul_le_mul_left _ hu
    _ = N^10 * (4^10 * N^11) := by ring

end CollatzMonks.R4
