import Ramanujanse.Spine.FixedLevels
import MethbokeAddon.EhrenfestObstruction.ReciprocalDrift
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
WA04: a sufficient weighted polynomial barrier receiver at unit viscosity
and unit reciprocal scale. The positive weight and its derivative
estimates must be constructed independently in WX01.
-/

set_option autoImplicit false

open Set SingularClosure MethbokeAddon.EhrenfestObstruction

namespace Ramanujanse

noncomputable section

/-- Signed native cubic production minus viscous loss and the quadratic
enstrophy threshold. The native signed nonlinear power is minus W. -/
def physicalBarrier (a : SmoothDatum) (gamma : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  -(coefficientLaplacianSquare (n + 1)
      ((canonicalFamily 1 unitViscosity_pos a n).coeff t) +
    coefficientEnstrophyNonlinearPower (n + 1)
      ((canonicalFamily 1 unitViscosity_pos a n).coeff t)) -
  gamma * (1 + canonicalEnstrophy 1 unitViscosity_pos a n t) ^ 2

theorem PHYSICAL_BARRIER_IFF_DRIFT
    (a : SmoothDatum) (gamma : ℝ) (n : ℕ) (t : ℝ) :
    0 ≤ physicalBarrier a gamma n t ↔
      canonicalDrift 1 unitViscosity_pos a 1 n t ≤ -gamma := by
  have he := canonical_enstrophy_nonneg 1 unitViscosity_pos a n t
  have hbase : 0 < 1 + canonicalEnstrophy 1 unitViscosity_pos a n t := by
    linarith
  have hden : 0 < (1 + canonicalEnstrophy 1 unitViscosity_pos a n t) ^ 2 :=
    pow_pos hbase 2
  have hd :
      canonicalDrift 1 unitViscosity_pos a 1 n t =
        (coefficientLaplacianSquare (n + 1)
            ((canonicalFamily 1 unitViscosity_pos a n).coeff t) +
          coefficientEnstrophyNonlinearPower (n + 1)
            ((canonicalFamily 1 unitViscosity_pos a n).coeff t)) /
        (1 + canonicalEnstrophy 1 unitViscosity_pos a n t) ^ 2 := by
    simp only [canonicalDrift, reciprocalDrift, canonicalEnstrophy,
      one_mul, div_one]
  rw [hd, div_le_iff₀ hden]
  unfold physicalBarrier
  constructor <;> intro h <;> linarith

/-- An explicit sufficient regularity/derivative packet, separately for
each fixed enstrophy level and all eventual actual cutoffs. The functions
w and rate may depend on the level and cutoff. No bound on w or rate is
presumed from Ramanujan. -/
def FixedLevelWeightedBarrier (a : SmoothDatum) (gamma : ℝ) : Prop :=
  ∀ m : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ w rate : ℝ → ℝ,
      0 ≤ w 0 * physicalBarrier a gamma n 0 ∧
      ∀ t : ℝ,
        PreHit (canonicalEnstrophy 1 unitViscosity_pos a n)
          ((m : ℝ) + 1) (1 / gamma) t →
        0 < w t ∧
        ContinuousOn (fun s => w s * physicalBarrier a gamma n s) (Icc 0 t) ∧
        ∀ s ∈ Ioo (0 : ℝ) t,
          HasDerivAt (fun x => w x * physicalBarrier a gamma n x) (rate s) s ∧
          0 ≤ rate s

/-- The weighted barrier cannot decrease below its initial nonnegative
value on any pre-hit slab. The proof uses the mean value theorem. -/
theorem FIXED_LEVELS_OF_WEIGHTED_BARRIER
    (a : SmoothDatum) (gamma : ℝ)
    (h : FixedLevelWeightedBarrier a gamma) :
    FixedLevelBound 1 unitViscosity_pos a 1 gamma := by
  intro m
  obtain ⟨n₀, hn₀⟩ := h m
  refine ⟨n₀, ?_⟩
  intro n hn t ht
  obtain ⟨w, rate, hstart, hslab⟩ := hn₀ n hn
  obtain ⟨hw, hcont, hderiv⟩ := hslab t ht
  have hprod : 0 ≤ w t * physicalBarrier a gamma n t := by
    by_cases hz : t = 0
    · simpa only [hz] using hstart
    · have hT : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hz)
      obtain ⟨s, hs, hslope⟩ :=
        exists_hasDerivAt_eq_slope
          (fun x => w x * physicalBarrier a gamma n x) rate hT hcont
          (fun x hx => (hderiv x hx).1)
      have hr := (hderiv s hs).2
      rw [hslope] at hr
      have hrate : 0 ≤
          (w t * physicalBarrier a gamma n t -
            w 0 * physicalBarrier a gamma n 0) / t := by
        simpa only [sub_zero] using hr
      have hdiff := (le_div_iff₀ hT).mp hrate
      linarith
  have hbarrier : 0 ≤ physicalBarrier a gamma n t := by
    by_contra hb
    exact (not_lt_of_ge hprod) (mul_neg_of_pos_of_neg hw (lt_of_not_ge hb))
  exact (PHYSICAL_BARRIER_IFF_DRIFT a gamma n t).mp hbarrier

theorem UNIT_STOPPED_OF_WEIGHTED_BARRIER
    (a : SmoothDatum) (gamma : ℝ) (hg : 0 < gamma)
    (h : FixedLevelWeightedBarrier a gamma) :
    StoppedCommutatorBound 1 :=
  UNIT_STOPPED_OF_FIXED_LEVELS a gamma hg
    (FIXED_LEVELS_OF_WEIGHTED_BARRIER a gamma h)

end
end Ramanujanse
