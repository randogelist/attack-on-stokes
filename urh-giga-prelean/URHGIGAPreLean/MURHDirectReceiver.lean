import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.M_URH_EQUIVALENCE.main

/-!
# Direct integrated-potential receiver lemma (BX109 formalization target)

The frozen M_URH provider is the exact type
  MURHEquivalence.Provider = ℕ → ℕ → ℤ.

This file formalizes the receiver-side implication only:
an integrated bound on the actual signedPrefix values implies Pass and hence
AllPass / SpecNonhalt. It does not construct the provider, prove the
integrated bound from GIGA, or establish RowCalibration/Coverage.
-/

set_option autoImplicit false

namespace MURHEquivalence

/-- The unscaled integrated potential; it is 200 times the sum of the
signedPrefix values used by the frozen digit receiver. -/
def IntegratedPotential (h : Provider) (L j k : ℕ) : ℚ :=
  200 * (∑ r ∈ Finset.range (k ^ 2), signedPrefix h L j r)

/-- Exact receiver-side cubic bound. -/
def IntegratedCubicBound (h : Provider) (L : ℕ) : Prop :=
  ∀ j k : ℕ, 1 ≤ j → 2 ≤ k →
    IntegratedPotential h L j k ≤ 200 * (k : ℚ) ^ 3

/-- Floor is bounded above by its rational input, term by term. -/
theorem cubicSum_le_signedPrefix
    (h : Provider) (L j k : ℕ) :
    (cubicSum h L j k : ℚ) ≤
      ∑ r ∈ Finset.range (k ^ 2), signedPrefix h L j r := by
  rw [cubicSum, Int.cast_sum]
  refine Finset.sum_le_sum fun r hr => ?_
  change (digit h L j r : ℚ) ≤ signedPrefix h L j r
  exact_mod_cast (Int.floor_le (signedPrefix h L j r))

/-- The integrated potential bound gives the exact M_URH Pass inequality.
This is the existing receiver's direct integrated-prefix shortcut. -/
theorem pass_of_integratedCubicBound
    (h : Provider) (L j k : ℕ)
    (hb : IntegratedPotential h L j k ≤ 200 * (k : ℚ) ^ 3) :
    Pass h L j k := by
  have hs := cubicSum_le_signedPrefix h L j k
  have hp : (∑ r ∈ Finset.range (k ^ 2), signedPrefix h L j r) ≤
      (k : ℚ) ^ 3 := by
    dsimp [IntegratedPotential] at hb
    nlinarith [hb]
  have hc : (cubicSum h L j k : ℚ) ≤ (k : ℚ) ^ 3 := hs.trans hp
  change cubicSum h L j k ≤ (k : ℤ) ^ 3
  exact_mod_cast hc

/-- Uniform integrated cubic control is sufficient for AllPass. -/
theorem allPass_of_integratedCubicBound
    (h : Provider) (L : ℕ)
    (hb : IntegratedCubicBound h L) :
    AllPass h L := by
  intro j k hj hk
  exact pass_of_integratedCubicBound h L j k (hb j k hj hk)

/-- The existing finite-stage equivalence turns the same estimate into
SpecNonhalt without rebuilding the stage coding. -/
theorem specNonhalt_of_integratedCubicBound
    (h : Provider) (L : ℕ)
    (hb : IntegratedCubicBound h L) :
    SpecNonhalt h L :=
  (spec_nonhalt_iff h L).mpr (allPass_of_integratedCubicBound h L hb)

/-- Direct selected-target composition: only the actual provider bound,
RowCalibration and two-way Coverage remain as inputs. -/
theorem target_of_integratedCubicBound
    {h : Provider} {L : ℕ} {line : ℕ → Prop} {U : Prop}
    (hc : RowCalibration h L line)
    (cov : Coverage line U)
    (hb : IntegratedCubicBound h L) :
    U :=
  (spec_nonhalt_iff_target hc cov).mp
    (specNonhalt_of_integratedCubicBound h L hb)

end MURHEquivalence
