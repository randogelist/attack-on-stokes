import HLChan.PrimeRoot.Spine.ScoreTransfer

/-!
Switch between the normalized score and the ordinary count discrepancy.
The reference ratios and the input mean square each use half of ε.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open scoped Classical BigOperators Topology

namespace MasterPackage.HardyLittlewood.PrimeRoot

def ReferenceRange (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℕ in atTop, ∀ D ∈ family k (4 * t ^ 2),
    0 < expectedHits D (t ^ 2) ∧
    (expectedHits D (t ^ 2) / (t : ℝ) ^ 2) ^ 2 ≤ ((t : ℝ) ^ 2) ^ ε ∧
    ((t : ℝ) ^ 2 / expectedHits D (t ^ 2)) ^ 2 ≤ ((t : ℝ) ^ 2) ^ ε

def PlainAt (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop,
    ∀ B : ℕ, 1 ≤ B → B ≤ 4 * t ^ 2 →
      (∑ D ∈ family k B,
        ((primeTupleCount ⟨D⟩ (t ^ 2) : ℝ) - expectedHits D (t ^ 2)) ^ 2) ≤
          C * sparseBudget k t B ε

private theorem plain_row {x F A : ℝ} (N : ℝ) (hx : 0 < x) (hf : 0 < F)
    (hu : (F / x) ^ 2 ≤ A) (hl : (x / F) ^ 2 ≤ A) :
    (N - F) ^ 2 ≤ A * (x * N / F - x) ^ 2 ∧
    (x * N / F - x) ^ 2 ≤ A * (N - F) ^ 2 := by
  have h₁ : N - F = F / x * (x * N / F - x) := by field_simp <;> ring
  have h₂ : x * N / F - x = x / F * (N - F) := by field_simp <;> ring
  constructor
  · rw [h₁, mul_pow (F / x)]
    exact mul_le_mul_of_nonneg_right hu (sq_nonneg _)
  · rw [h₂, mul_pow (x / F)]
    exact mul_le_mul_of_nonneg_right hl (sq_nonneg _)

private theorem plain_sum_le {k t B : ℕ} {ε C : ℝ} (ht : 0 < (t : ℝ))
    (f g : Finset ℕ → ℝ)
    (hf : (∑ D ∈ family k B, (f D) ^ 2) ≤ C * sparseBudget k t B (ε / 2))
    (hg : ∀ D ∈ family k B, (g D) ^ 2 ≤ ((t : ℝ) ^ 2) ^ (ε / 2) * (f D) ^ 2) :
    (∑ D ∈ family k B, (g D) ^ 2) ≤ C * sparseBudget k t B ε := by
  calc
    _ ≤ ∑ D ∈ family k B, ((t : ℝ) ^ 2) ^ (ε / 2) * (f D) ^ 2 := Finset.sum_le_sum hg
    _ = ((t : ℝ) ^ 2) ^ (ε / 2) * ∑ D ∈ family k B, (f D) ^ 2 := by rw [← Finset.mul_sum]
    _ ≤ ((t : ℝ) ^ 2) ^ (ε / 2) * (C * sparseBudget k t B (ε / 2)) :=
      mul_le_mul_of_nonneg_left hf (by positivity)
    _ = _ := by
      unfold sparseBudget
      rw [show 1 + ε = ε / 2 + (1 + ε / 2) by ring,
        Real.rpow_add (pow_pos ht 2) (ε / 2) (1 + ε / 2)]
      ring

theorem fixed_iff_plain {k : ℕ} (h : ReferenceRange k) : FixedAt k 4 ↔ PlainAt k := by
  constructor
  · intro hfix ε he
    obtain ⟨C, hC, hc⟩ := hfix (ε / 2) (half_pos he)
    refine ⟨C, hC, ?_⟩
    filter_upwards [hc, h (ε / 2) (half_pos he), eventually_ge_atTop (1 : ℕ)] with t hm hr ht
    intro B hb hbt
    have hp : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t from ht)
    refine plain_sum_le (ε := ε) hp (fun D => idealScore t D - (t : ℝ) ^ 2)
      (fun D => (primeTupleCount ⟨D⟩ (t ^ 2) : ℝ) - expectedHits D (t ^ 2)) (hm B hb hbt) ?_
    intro D hd
    obtain ⟨hf, hu, hl⟩ := hr D (family_mono k hbt hd)
    exact (plain_row (primeTupleCount ⟨D⟩ (t ^ 2) : ℝ) (pow_pos hp 2) hf hu hl).1
  · intro hplain ε he
    obtain ⟨C, hC, hc⟩ := hplain (ε / 2) (half_pos he)
    refine ⟨C, hC, ?_⟩
    filter_upwards [hc, h (ε / 2) (half_pos he), eventually_ge_atTop (1 : ℕ)] with t hm hr ht
    intro B hb hbt
    have hp : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t from ht)
    unfold familyMass
    refine plain_sum_le (ε := ε) hp
      (fun D => (primeTupleCount ⟨D⟩ (t ^ 2) : ℝ) - expectedHits D (t ^ 2))
      (fun D => idealScore t D - (t : ℝ) ^ 2) (hm B hb hbt) ?_
    intro D hd
    obtain ⟨hf, hu, hl⟩ := hr D (family_mono k hbt hd)
    exact (plain_row (primeTupleCount ⟨D⟩ (t ^ 2) : ℝ) (pow_pos hp 2) hf hu hl).2

end MasterPackage.HardyLittlewood.PrimeRoot
