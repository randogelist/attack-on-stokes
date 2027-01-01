import CollatzDeltaOne.AveragedPrefixes.Spine.Early

/-! A direct conversion of the weighted shell in HarvestTransfer §8.
At input cutoff n take the shell with index floor(9n/8). For large n
this gives 49 n < 100 x and x ≤ n. The relative loss in the coefficient
from 1.06915 to 1.06 allows an eventual estimate at every cutoff. -/
namespace CollatzDeltaOne.AveragedPrefixes
noncomputable section
open Finset Filter
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

/-- This hypothesis refers only to the reciprocal mass and clock
on one shell. It assumes neither limit law nor any density lower bound. -/
def HarvestShell (c : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ s : Finset ℕ,
    s ⊆ oldOdd c n ∧ (∀ x ∈ s, 49*n < 100*x) ∧
    (106 : ℝ) ≤ 100 * (2 : ℝ)^37796 * ∑ x ∈ s, 1 / (x : ℝ)

private theorem bill {n K : ℕ} {s : Finset ℕ}
    (low : ∀ x ∈ s, 49*n < 100*x)
    (pay : (106 : ℝ) ≤ 100 * (K : ℝ) * ∑ x ∈ s, 1 / (x : ℝ)) :
    5194*n ≤ 10000*(K*s.card) := by
  have hw : (49 : ℝ) * n * (∑ x ∈ s, 1 / (x : ℝ)) ≤ 100 * s.card := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _x ∈ s, (100 : ℝ) := by
        apply Finset.sum_le_sum
        intro x hx
        have h := low x hx
        have hx' : (0 : ℝ) < x := Nat.cast_pos.mpr (by omega)
        rw [← mul_div_assoc, mul_one]
        exact (div_le_iff₀ hx').mpr (by exact_mod_cast h.le)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h₁ := mul_le_mul_of_nonneg_left pay (show 0 ≤ (49 : ℝ) * n by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hw (show 0 ≤ (100 : ℝ) * K by positivity)
  have h : (5194 : ℝ)*n ≤ 10000 * ((K : ℝ)*s.card) := by linarith only [h₁,h₂]
  exact_mod_cast h

private theorem shell_split {c : ℝ} {n : ℕ} {s : Finset ℕ}
    (sub : s ⊆ oldOdd c n) (low : ∀ x ∈ s, 49*n < 100*x) :
    (oldOdd c (49*n/100)).card + s.card ≤ (oldOdd c n).card := by
  have hd : Disjoint (oldOdd c (49*n/100)) s := by
    apply Finset.disjoint_left.mpr
    intro x hx hs
    have hu := (mem_Icc.mp (mem_filter.mp hx).1).2
    have hl := low x hs
    omega
  rw [← Finset.card_union_of_disjoint hd]
  apply Finset.card_le_card
  intro x hx
  rcases mem_union.mp hx with hx | hx
  · obtain ⟨hl,hh⟩ := mem_filter.mp hx
    obtain ⟨hp,hu⟩ := mem_Icc.mp hl
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,by omega⟩,hh⟩
  · exact sub hx

private theorem bootstrap {O : ℕ → ℕ} {K : ℕ}
    (h : ∀ᶠ n : ℕ in atTop, ∃ b : ℕ, 5194*n ≤ 10000*(K*b) ∧
      O (49*n/100) + b ≤ O n) :
    ∀ᶠ n : ℕ in atTop, n ≤ K * O n := by
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 h
  let C := 101*(n₀+300)
  have p : ∀ n : ℕ, 101*n ≤ 100*(K*O n)+C := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases small : n ≤ n₀+300
      · unfold C
        omega
      obtain ⟨b,hb,hc⟩ := h₀ n (by omega)
      have hd := Nat.mul_le_mul_left K hc
      rw [Nat.mul_add] at hd
      have hh := ih (49*n/100) (by omega)
      omega
  filter_upwards [eventually_ge_atTop C] with n hn
  have hp := p n
  omega

theorem harvest_to_oldOdd {c : ℝ} (h : HarvestShell c) :
    ∀ᶠ n : ℕ in atTop, n ≤ 2^37796 * (oldOdd c n).card := by
  apply bootstrap (O := fun n => (oldOdd c n).card)
  unfold HarvestShell at h
  filter_upwards [h] with n hn
  obtain ⟨s,hs,hl,hp⟩ := hn
  refine ⟨s.card, bill hl ?_, shell_split hs hl⟩
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hp

end
end CollatzDeltaOne.AveragedPrefixes
