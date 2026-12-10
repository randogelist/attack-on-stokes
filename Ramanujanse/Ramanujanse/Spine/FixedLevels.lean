import MethbokeAddon.EhrenfestObstruction.Root
import Mathlib.Data.Nat.Find

/-!
WA03: exact fixed-level receiver for the literal stopped predicate.
This proves the diagonal part of the paper normalization, not existence
of a stopped witness or the viscosity/reciprocal-scale equivalences.
-/

set_option autoImplicit false

open Filter MethbokeAddon.EhrenfestObstruction

namespace Ramanujanse

noncomputable section

theorem unitViscosity_pos : (0 : ℝ) < 1 := zero_lt_one

/-- All fixed positive integer levels, for one datum, viscosity,
reciprocal scale and drift constant. The logical cutoff n means n+1. -/
def FixedLevelBound (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    (eStar gamma : ℝ) : Prop :=
  ∀ m : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ t : ℝ,
    PreHit (canonicalEnstrophy ν hν a n) ((m : ℝ) + 1)
      (1 / gamma) t →
    canonicalDrift ν hν a eStar n t ≤ -gamma

/-- A literal divergent-threshold witness supplies every fixed level. -/
theorem FIXED_LEVELS_OF_STOPPED
    (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    (eStar gamma : ℝ) (R : ℕ → ℝ)
    (h : StoppedForDatum ν hν a eStar gamma R) :
    FixedLevelBound ν hν a eStar gamma := by
  rcases h with ⟨_, _, _, hlim, n₀, hstop⟩
  intro m
  obtain ⟨n₁, hn₁⟩ := tendsto_atTop_atTop.mp hlim ((m : ℝ) + 1)
  refine ⟨max n₀ n₁, ?_⟩
  intro n hn t ht
  apply hstop n (le_trans (le_max_left _ _) hn) t
  refine ⟨ht.1, ht.2.1, ?_⟩
  intro s hs hst
  exact (ht.2.2 s hs hst).trans_le
    (hn₁ n (le_trans (le_max_right _ _) hn))

/-- Diagonal threshold selection using the largest certified level
not exceeding the cutoff index. No monotonicity of the supplied
per-level indices is required. -/
theorem STOPPED_OF_FIXED_LEVELS
    (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    (eStar gamma : ℝ) (he : 0 < eStar) (hg : 0 < gamma)
    (h : FixedLevelBound ν hν a eStar gamma) :
    ∃ R : ℕ → ℝ, StoppedForDatum ν hν a eStar gamma R := by
  classical
  let c (m : ℕ) : ℕ := Classical.choose (h m)
  have hc (m : ℕ) : ∀ n : ℕ, c m ≤ n → ∀ t : ℝ,
      PreHit (canonicalEnstrophy ν hν a n) ((m : ℝ) + 1)
        (1 / gamma) t →
      canonicalDrift ν hν a eStar n t ≤ -gamma :=
    Classical.choose_spec (h m)
  let k (n : ℕ) : ℕ := Nat.findGreatest (fun j => c j ≤ n) n
  let R (n : ℕ) : ℝ := (k n : ℝ) + 1
  have hpos : ∀ n : ℕ, 0 < R n := by
    intro n
    have hk : 0 ≤ (k n : ℝ) := Nat.cast_nonneg _
    change 0 < (k n : ℝ) + 1
    linarith
  have hlim : Tendsto R atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro b
    obtain ⟨m, hm⟩ := exists_nat_gt b
    refine ⟨max m (c m), ?_⟩
    intro n hn
    have hmn : m ≤ n := le_trans (le_max_left _ _) hn
    have hcn : c m ≤ n := le_trans (le_max_right _ _) hn
    have hmk : m ≤ k n :=
      Nat.le_findGreatest (P := fun j : ℕ => c j ≤ n) hmn hcn
    have hmkR : (m : ℝ) ≤ (k n : ℝ) := by exact_mod_cast hmk
    change b ≤ (k n : ℝ) + 1
    linarith
  refine ⟨R, ?_⟩
  unfold StoppedForDatum
  refine ⟨he, hg, hpos, hlim, c 0, ?_⟩
  intro n hn t ht
  have hkn : c (k n) ≤ n :=
    Nat.findGreatest_spec (P := fun j : ℕ => c j ≤ n)
      (Nat.zero_le n) hn
  exact hc (k n) n hkn t ht

/-- Exact fixed-level normal form with the two scales held fixed. -/
theorem FIXED_LEVELS_IFF_EXISTS_STOPPED
    (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    (eStar gamma : ℝ) (he : 0 < eStar) (hg : 0 < gamma) :
    FixedLevelBound ν hν a eStar gamma ↔
      ∃ R : ℕ → ℝ, StoppedForDatum ν hν a eStar gamma R := by
  constructor
  · exact STOPPED_OF_FIXED_LEVELS ν hν a eStar gamma he hg
  · rintro ⟨R, hR⟩
    exact FIXED_LEVELS_OF_STOPPED ν hν a eStar gamma R hR

/-- Sufficient unit-scale packet for the literal native existential. -/
theorem UNIT_STOPPED_OF_FIXED_LEVELS
    (a : SmoothDatum) (gamma : ℝ) (hg : 0 < gamma)
    (h : FixedLevelBound 1 unitViscosity_pos a 1 gamma) :
    StoppedCommutatorBound 1 := by
  obtain ⟨R, hR⟩ := STOPPED_OF_FIXED_LEVELS 1 unitViscosity_pos a
    1 gamma zero_lt_one hg h
  unfold StoppedCommutatorBound
  exact ⟨unitViscosity_pos, a, 1, gamma, R, hR⟩

end
end Ramanujanse
