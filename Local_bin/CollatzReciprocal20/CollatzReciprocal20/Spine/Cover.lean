import CollatzReciprocal20.Spine.BudgetChoice
import CollatzReciprocal20.Spine.PathBudget

/-! The finite covering inequality still to be proved for actual words.
Once a block length is fixed, both local terms have uniform bounds.
There is no choice of asymptotic constants depending on a frequency. -/

namespace CollatzRS20
open Finset
set_option maxHeartbeats 2400000

def coveredAt (M g r a : ℕ) : Prop :=
  ∃ (n b : ℕ) (S : Finset ℕ), ¬4 ∣ b ∧ S.card ≤ recordBudget (g+3) (2*M+1) ∧
    (shortCount r a M : ℝ) / 4^(9*r/10) ≤
      (((2*M+1 : ℕ) : ℝ) + 1) * ((∑ j ∈ range n, earlyMass (4^g+j)) +
        ((sparseWords (4^g) (g+3) b S).card : ℝ) / 4^(4^g))

def BlockCover (M : ℕ) : Prop :=
  ∀ g : ℕ, ∃ R : ℕ, ∀ r > R, ∀ a : ℕ, ¬3 ∣ a → coveredAt M g r a

def WindowCover (M : ℕ) : Prop :=
  ∀ g : ℕ, ∃ R : ℕ, ∀ r > R, ∀ a : ℕ, ¬3 ∣ a → ∀ i ≤ M,
    ∃ (n b : ℕ) (S : Finset ℕ), ¬4 ∣ b ∧ S.card ≤ recordBudget (g+3) (2*M+1) ∧
      ((windowWords (3*3^r) a (9*r/10) M (4^g) i).card : ℝ) / 4^(9*r/10) ≤
        (∑ j ∈ range n, earlyMass (4^g+j)) +
          ((sparseWords (4^g) (g+3) b S).card : ℝ) / 4^(4^g)

theorem block_cover_of_windows {M : ℕ} (h : WindowCover M) : BlockCover M := by
  intro g
  obtain ⟨R,hR⟩ := h g
  refine ⟨R + 2*(M*(4^g+1)),?_⟩
  intro r hr a ha
  let W := windowWords (3*3^r) a (9*r/10) M (4^g)
  have he : (range (M+1)).Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  obtain ⟨i,hi,hmax⟩ := exists_max_image (range (M+1)) (fun k => (W k).card) he
  obtain ⟨n,b,S,hb,hS,hu⟩ := hR r (by omega) a ha i (Nat.le_of_lt_succ (mem_range.mp hi))
  refine ⟨n,b,S,hb,hS,?_⟩
  have hc : shortCount r a M ≤ M*(W i).card := by
    refine (shortCount_windows r a M (4^g) (by omega)).trans ?_
    calc
      _ ≤ ∑ _k ∈ range M, (W i).card := by
        refine sum_le_sum ?_
        intro k hk
        exact hmax k (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hk)))
      _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.cast_id, card_range]
  have hc' : (shortCount r a M : ℝ) ≤ (M:ℝ)*(W i).card := by exact_mod_cast hc
  refine (div_le_div_of_nonneg_right hc' (by positivity : 0 ≤ (4:ℝ)^(9*r/10))).trans ?_
  rw [mul_div_assoc]
  have hm : (M:ℝ) ≤ ((2*M+1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show M ≤ (2*M+1)+1 by omega)
  exact mul_le_mul hm hu (by positivity) (by positivity)

theorem scarcity_of_cover (M K : ℕ) (h : BlockCover M) :
    ∃ R : ℕ, ∀ r > R, ∀ a : ℕ, ¬3 ∣ a → K * shortCount r a M ≤ 4^(9*r/10) := by
  let J := 2*M+1
  let A := 2*K*(J+1)
  obtain ⟨g,ht,hs⟩ := simultaneous_budget J A
  obtain ⟨R,hR⟩ := h g
  refine ⟨R,?_⟩
  intro r hr a ha
  obtain ⟨n,b,S,hb,hS,he⟩ := hR r hr a ha
  let p := (shortCount r a M : ℝ) / 4^(9*r/10)
  let u := ∑ j ∈ range n, earlyMass (4^g+j)
  let v := ((sparseWords (4^g) (g+3) b S).card : ℝ) / 4^(4^g)
  have h₁ : (A:ℝ) * u ≤ 1 := ht n
  have h₂ : (A:ℝ) * v ≤ 1 := by
    dsimp only [v]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (4:ℝ)^(4^g)), one_mul]
    exact_mod_cast hs b hb S hS
  have hm : p ≤ ((J:ℝ)+1) * (u+v) := he
  have hk : (K:ℝ)*p ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg K)
    have hA : (A:ℝ) = 2*K*((J:ℝ)+1) := by dsimp only [A]; push_cast <;> rfl
    rw [hA] at h₁ h₂
    linarith only [hh,h₁,h₂]
  dsimp only [p] at hk
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (4:ℝ)^(9*r/10)), one_mul] at hk
  exact_mod_cast hk

theorem fixed_quota_of_cover {N : ℕ} (h : BlockCover (300*N + 140)) : FixedQuota N :=
  scarcity_of_cover (300*N + 140) (4 * 20^N) h

end CollatzRS20
