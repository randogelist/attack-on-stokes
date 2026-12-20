import FRONTIER_PRIME.Spine.Series
import FRONTIER_PRIME.Spine.Telescope

/-! Dyadic intervals (n,2n] and strict tails. -/
noncomputable section
namespace FrontierPrime
open scoped Classical

def BlockBound (w : ℕ → ℝ) (b : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (∑ i ∈ Finset.Ioc n (2*n), w i) ≤ C * rate b n

def TailBound (w : ℕ → ℝ) (b : ℕ) : Prop :=
  Summable w ∧ ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (∑' i : ℕ, if n < i then w i else 0) ≤ C * profile b n

theorem window_le (S : ℕ → Prop) (f : ℕ → ℝ) (n : ℕ) (u : ℝ)
    (h : ∀ i ∈ Finset.Ioc n (2*n), S i → f i ≤ u) :
    (∑ i ∈ Finset.Ioc n (2*n), if S i then f i else 0) ≤
      (((Finset.Ioc n (2*n)).filter S).card : ℝ) * u := by
  rw [← Finset.sum_filter]
  calc
    _ ≤ ∑ _i ∈ (Finset.Ioc n (2*n)).filter S, u := by
      exact Finset.sum_le_sum fun i hi =>
        h i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
    _ = _ := by simp

theorem tail_of_block (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (b : ℕ)
    (hb : b = 1 ∨ b = 2) (h : BlockBound w b) : TailBound w b := by
  obtain ⟨C,hC,N,hN⟩ := h
  obtain ⟨K,hK,M,hM,hd⟩ := rate_le_drop b hb
  obtain ⟨A,hA,hp⟩ := profile_nonneg b hb
  let T := max N (max M A)
  have hNT : N ≤ T := le_max_left _ _
  have hMT : M ≤ T := (le_max_left M A).trans (le_max_right _ _)
  have hAT : A ≤ T := (le_max_right M A).trans (le_max_right _ _)
  let P := fun i : ℕ => (C * K) * profile b i
  have ht := summable_tail_of_blocks w P T (hM.trans hMT) hw
    (fun n hn => mul_nonneg (mul_pos hC hK).le (hp n (hAT.trans hn))) (by
      intro n hn
      refine (hN n (hNT.trans hn)).trans ?_
      calc
        _ ≤ C * (K * (profile b n - profile b ((2*n : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (hd n (hMT.trans hn)) hC.le
        _ = P n - P (2*n) := by unfold P; ring)
  exact ⟨ht.1, C*K, mul_pos hC hK, T, ht.2⟩

theorem large_log : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 ≤ n ∧ 4 ≤ Real.log (n : ℝ) := by
  obtain ⟨N,h⟩ := exists_nat_gt (Real.exp 4)
  refine ⟨N, fun n hn => ?_⟩
  have hn' : Real.exp 4 < (n : ℝ) :=
    lt_of_lt_of_le h (by exact_mod_cast hn)
  have hpos := (Real.exp_pos 4).trans hn'
  refine ⟨Nat.one_le_iff_ne_zero.mpr ?_, ?_⟩
  · intro hn0
    simp [hn0] at hpos
  · simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hn'.le

end FrontierPrime
end
