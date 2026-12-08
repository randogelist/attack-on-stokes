import Zeta7Spine.L1RNG.SeedSpace_uncompiled

/-!
B01. Sound transfer from an actual local rank budget and ordinary prime
window bounds to a cofinal logarithmic denominator margin. All primes
are charged, including the exceptional bucket. This is a proof receiver,
not a supply of the seed-dependent bounds.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace Zeta7Spine.L1RNG

namespace RationalProfile

/-- All primes in a fixed rational profile cell and the actual small band. -/
def windowPrimes (P : RationalProfile) (k : ℕ) (i : P.Index) : Finset ℕ :=
  (Finset.range (k / 5 + 1)).filter (fun p =>
    Nat.Prime p ∧ (P.cell i).left < (p : ℚ) / (k : ℚ) ∧
      (p : ℚ) / (k : ℚ) ≤ (P.cell i).right)

def windowMass (P : RationalProfile) (k : ℕ) (i : P.Index) : ℝ :=
  ∑ p ∈ P.windowPrimes k i, Real.log (p : ℝ)

end RationalProfile

namespace DecodedSeed

theorem bucketMass_le_window {s : Seed} (d : DecodedSeed s)
    (k : ℕ) (i : s.profile.Index)
    (hrouted : ∀ p ∈ d.bucketPrimes k (some i),
      (s.profile.cell i).left < (p : ℚ) / (k : ℚ) ∧
        (p : ℚ) / (k : ℚ) ≤ (s.profile.cell i).right) :
    d.bucketMass k (some i) ≤ s.profile.windowMass k i := by
  unfold bucketMass RationalProfile.windowMass
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    have hsmall := d.bucket_mem_small k p (some i) hp
    have hcut : p ≤ k / 5 := (Finset.mem_filter.mp hsmall).2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hcut),
        d.family.prime_of_mem_small k p hsmall, hrouted p hp⟩
  · intro p hp _
    have hprime : Nat.Prime p := (Finset.mem_filter.mp hp).2.1
    have hp1 : 1 ≤ p := le_trans (by decide : 1 ≤ (2 : ℕ)) hprime.two_le
    exact Real.log_nonneg (by exact_mod_cast hp1)

end DecodedSeed

/-- Each obligation concerns the one decoded family. The actual denominator
bound is derived below, not an independent field. Window bounds are an
ordinary PNT attachment interface; no conjectural prime distribution
assumption is needed by the intended fixed rational-cell application. -/
structure ArithmeticCertificate {s : Seed} (d : DecodedSeed s) : Prop where
  profile_valid : s.profile.Valid
  exceptional_nonneg : 0 ≤ s.exceptionalBudget
  cofinal : ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ d.scales k
  routed_inside : ∀ k : ℕ, d.scales k → ∀ i : s.profile.Index,
    ∀ p ∈ d.bucketPrimes k (some i),
      (s.profile.cell i).left < (p : ℚ) / (k : ℚ) ∧
        (p : ℚ) / (k : ℚ) ≤ (s.profile.cell i).right
  matrix_bound : ∀ k : ℕ, d.scales k →
    ∀ p ∈ d.family.smallPrimes k, d.family.cost k p ≤ d.bound k p
  height_bound : ∃ N : ℕ, ∀ k : ℕ, N ≤ k → d.scales k →
    ∀ i : s.profile.Index, ∀ p ∈ d.bucketPrimes k (some i),
      (d.bound k p : ℝ) ≤ (k : ℝ) * (s.profile.height i : ℝ)
  prime_window_bound : ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → d.scales k →
      ∀ i : s.profile.Index, s.profile.windowMass k i ≤
        ((s.profile.width i : ℝ) + ε) * (k : ℝ)
  exceptional_bound : ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → d.scales k →
      d.bucketCost k none ≤
        ((s.exceptionalBudget : ℝ) + ε) * (k : ℝ) ^ (2 : ℕ)

namespace ArithmeticCertificate

/-- Exact rational profile integration controls the complete small-prime
denominator on the very same cofinal set. The uniform window slack is
chosen after the finite sum of heights is known. -/
theorem asymptotic_cost_bound {s : Seed} {d : DecodedSeed s}
    (h : ArithmeticCertificate d) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → d.scales k →
      Real.log (d.family.smallDenominator k : ℝ) ≤
        ((s.score : ℝ) + ε) * (k : ℝ) ^ (2 : ℕ) := by
  let H : ℝ := ∑ i : s.profile.Index, (s.profile.height i : ℝ)
  have hheight_nonneg (i : s.profile.Index) :
      0 ≤ (s.profile.height i : ℝ) := by
    exact_mod_cast h.profile_valid.height_nonneg i
  have hH : 0 ≤ H := Finset.sum_nonneg (fun i _ => hheight_nonneg i)
  have hHp : 0 < H + 1 := by linarith
  let u : ℝ := (ε / 2) / (H + 1)
  have hu : 0 < u := div_pos (half_pos hε) hHp
  have hu_eq : u * (H + 1) = ε / 2 := by
    exact div_mul_cancel₀ _ hHp.ne'
  have hu_budget : H * u ≤ ε / 2 := by
    nlinarith only [hu_eq, hu.le]
  obtain ⟨Nl, hNl⟩ := h.height_bound
  obtain ⟨Nw, hNw⟩ := h.prime_window_bound u hu
  obtain ⟨Ne, hNe⟩ := h.exceptional_bound (ε / 2) (half_pos hε)
  refine ⟨max Nl (max Nw Ne), ?_⟩
  intro k hk hscale
  have hlk : Nl ≤ k := (le_max_left Nl (max Nw Ne)).trans hk
  have hwk : Nw ≤ k :=
    ((le_max_left Nw Ne).trans (le_max_right Nl (max Nw Ne))).trans hk
  have hek : Ne ≤ k :=
    ((le_max_right Nw Ne).trans (le_max_right Nl (max Nw Ne))).trans hk
  have hcell (i : s.profile.Index) :
      d.bucketCost k (some i) ≤
        ((s.profile.height i : ℝ) * (s.profile.width i : ℝ) +
          (s.profile.height i : ℝ) * u) * (k : ℝ) ^ (2 : ℕ) := by
    have hcost := d.bucket_cost_le k i
      (fun p hp => h.matrix_bound k hscale p (d.bucket_mem_small k p (some i) hp))
      (hNl k hlk hscale i)
    have hmass := (d.bucketMass_le_window k i
      (h.routed_inside k hscale i)).trans (hNw k hwk hscale i)
    calc
      d.bucketCost k (some i) ≤
          ((k : ℝ) * (s.profile.height i : ℝ)) * d.bucketMass k (some i) :=
        hcost
      _ ≤ ((k : ℝ) * (s.profile.height i : ℝ)) *
          (((s.profile.width i : ℝ) + u) * (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hmass
          (mul_nonneg (Nat.cast_nonneg k) (hheight_nonneg i))
      _ = ((s.profile.height i : ℝ) * (s.profile.width i : ℝ) +
          (s.profile.height i : ℝ) * u) * (k : ℝ) ^ (2 : ℕ) := by ring
  have hsum : (∑ i : s.profile.Index, d.bucketCost k (some i)) ≤
      ((s.profile.norm : ℝ) + H * u) * (k : ℝ) ^ (2 : ℕ) := by
    calc
      _ ≤ ∑ i : s.profile.Index,
          ((s.profile.height i : ℝ) * (s.profile.width i : ℝ) +
            (s.profile.height i : ℝ) * u) * (k : ℝ) ^ (2 : ℕ) :=
        Finset.sum_le_sum (fun i _ => hcell i)
      _ = (∑ i : s.profile.Index,
          ((s.profile.height i : ℝ) * (s.profile.width i : ℝ) +
            (s.profile.height i : ℝ) * u)) * (k : ℝ) ^ (2 : ℕ) := by
        rw [Finset.sum_mul]
      _ = _ := by
        simp only [Finset.sum_add_distrib, s.profile.norm_cast, H, Finset.sum_mul]
  have hscore : (s.score : ℝ) =
      (s.profile.norm : ℝ) + (s.exceptionalBudget : ℝ) := by
    simp [Seed.score]
  have hcoeff : ((s.exceptionalBudget : ℝ) + ε / 2) +
      ((s.profile.norm : ℝ) + H * u) ≤ (s.score : ℝ) + ε := by
    rw [hscore]
    linarith only [hu_budget]
  calc
    Real.log (d.family.smallDenominator k : ℝ) =
        d.bucketCost k none + ∑ i : s.profile.Index, d.bucketCost k (some i) :=
      d.total_cost k
    _ ≤ ((s.exceptionalBudget : ℝ) + ε / 2) * (k : ℝ) ^ (2 : ℕ) +
        ((s.profile.norm : ℝ) + H * u) * (k : ℝ) ^ (2 : ℕ) :=
      add_le_add (hNe k hek hscale) hsum
    _ = (((s.exceptionalBudget : ℝ) + ε / 2) +
        ((s.profile.norm : ℝ) + H * u)) * (k : ℝ) ^ (2 : ℕ) := by ring
    _ ≤ ((s.score : ℝ) + ε) * (k : ℝ) ^ (2 : ℕ) :=
      mul_le_mul_of_nonneg_right hcoeff (sq_nonneg (k : ℝ))

end ArithmeticCertificate

end Zeta7Spine.L1RNG
