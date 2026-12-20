import New.Endgame.ShortAndEnough
import RHRed.Radial

/-!
The remainder formula adapts New/Endgame/ShortAndEnough.lean from the compact
GRH proof by Levent Alpöge with Claude, copyright 2026 Anthropic, PBC.
See the compact project's NOTICE and LICENSE (Apache 2.0).

Keep the contribution at x₁ on every top. Only the difference between
the two shell weights has to be transported through the Galois action.
-/

namespace RHRed.RadialOrbit

open Finset Parameters Real Data NumberField
open scoped Classical

variable {P : Parameters} (D : Data P)

private theorem allThick : (univ : Finset D.Φ).filter (· ∈ D.thick) = D.thick := by
  ext σ
  simp

/-- Transport the weighted indicator from the tops to the thick places. -/
theorem orbit (ν : ℕ) (b : ℝ) :
    #{τ ∈ D.tops | D.placeOfInt (-ν) * τ ∈ D.thick} * (lambdaClass P.d 1 ν * b) =
      #D.thick * (lambdaClass P.d P.N₀ ν * b) := by
  rw [card_filter, tops, sum_filter, ← (Equiv.divRight (D.placeOfInt (-ν))).sum_comp]
  simp +contextual [← sum_filter, lambdaClass, filter_inter, Unique.eq_default,
    placeClass_of_thick, @eq_comm _ˣ (-1), apply_ite card, div_eq_one, Set.indicator]

/-- The second weight applies on every top before the correction. -/
theorem orbitRow (ν : ℕ) (u v : ℝ) :
    (∑ τ ∈ D.tops, lambdaClass P.d 1 ν *
      (if D.placeOfInt (-ν) * τ ∈ D.thick then u else v)) =
    #D.thick * (lambdaClass P.d P.N₀ ν * u) -
    #D.thick * (lambdaClass P.d P.N₀ ν * v) +
    #D.tops * (lambdaClass P.d 1 ν * v) := by
  calc
    _ = ∑ τ ∈ D.tops, ((if D.placeOfInt (-ν) * τ ∈ D.thick then
        lambdaClass P.d 1 ν * (u - v) else 0) + lambdaClass P.d 1 ν * v) := by
      refine sum_congr rfl fun τ _ => ?_
      by_cases h : D.placeOfInt (-ν) * τ ∈ D.thick <;> simp [h, mul_sub]
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, orbit]
      simp [mul_sub]

/-- The same decomposition gives the mean logarithmic weight. -/
private theorem sumLog :
    (∑ σ, (D.nominalWeight σ).log) =
    #D.thick * (D.logX₁ - D.logX) + D.f * (log D.a - D.logX₁) := by
  calc
    _ = ∑ σ : D.Φ, ((if σ ∈ D.thick then D.logX₁ - D.logX else 0) +
        (log D.a - D.logX₁)) := by
      refine sum_congr rfl fun σ _ => ?_
      by_cases h : σ ∈ D.thick <;>
        simp [nominalWeight, h, log_div, (HasLogBound.pos D).ne'] <;> ring
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, allThick]
      simp only [sum_const, nsmul_eq_mul, card_univ, Data.f, numInfPlaces]

/-- Recover the compact remainder statement without counting either complement. -/
theorem remainder_eq : D.remainder = D.a * (#D.thick *
    (primeError P.d P.N₀ D.x - primeError P.d P.N₀ D.x₁) + #D.tops * primeError P.d 1 D.x₁) := by
  have asks : ∑ τ ∈ D.tops, D.primeSum D.a τ = D.a * (#D.thick * (primeError P.d P.N₀ D.x -
    primeError P.d P.N₀ D.x₁) + #D.tops * primeError P.d 1 D.x₁ + (#D.thick *
    ((D.logX - D.logX₁) / P.N₀.totient) + #D.tops * (D.logX₁ - 1 - chowlaSelbergConst P.d))) := by
    unfold primeSum
    rw [sum_comm]
    simp only [nominalWeight, div_ite, sub_ite, apply_ite posPart, orbitRow]
    simp [sum_sub_distrib, sum_add_distrib, re_logDerivMean_one, ← mul_sum, RHRed.Radial.primeError_eq_sum D.a D.logX₁.exp_pos
      D.le_of_hasLogBound, RHRed.Radial.primeError_eq_sum D.a D.logX.exp_pos D.le_of_hasLogBound, ← sum_div]
    field [(HasLogBound.pos D).ne']
  have main : #D.tops * D.mainAsk = D.a * (#D.thick * ((D.logX - D.logX₁) / P.N₀.totient) +
      #D.tops * (D.logX₁ - 1 - chowlaSelbergConst P.d)) := by
    rw [mainAsk, sumLog]
    simp [Data.f, card_infinitePlace_E, show #D.tops = _ by apply card_placeClass_eq]
    field [(HasLogBound.pos D).ne']
  simp [asks, main, Data.remainder, sum_sub_distrib]
  ring

#print axioms RHRed.RadialOrbit.remainder_eq

end RHRed.RadialOrbit
