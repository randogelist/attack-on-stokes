import CollatzDeltaOne.Positive.EnergyStep

/-! Scale, tail, and contraction certificates for the weighted carry method. -/
noncomputable section
namespace CollatzDeltaOne.Positive.Sharp.Energy
open Finset CollatzUniformPrefixBound CollatzUniformPrefixBound.Carry
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1100

open Ladder

theorem power1 : Bound 1 624 := by
  have hs : Adequate 63 16 624 := ⟨by decide, by decide, by decide, by decide⟩
  have hq : Enough 1 63 16 := by norm_num [Enough, eps]
  exact next_order initial hs hq
    (by norm_num [tailCost, Effective.geom,
      ConditionalClosure.Reciprocal20.expConstant, Nat.factorial])

theorem power2 : Bound 2 1742 := by
  have hs : Adequate 118 19 1118 := ⟨by decide, by decide, by decide, by decide⟩
  have hq : Enough 2 118 19 := by norm_num [Enough, eps]
  exact next_order power1 hs hq
    (by norm_num [tailCost, Effective.geom,
      ConditionalClosure.Reciprocal20.expConstant, Nat.factorial])

theorem power3 : Bound 3 3351 := by
  have hs : Adequate 173 21 1609 := ⟨by decide, by decide, by decide, by decide⟩
  have hq : Enough 3 173 21 := by norm_num [Enough, eps]
  exact next_order power2 hs hq
    (by norm_num [tailCost, Effective.geom,
      ConditionalClosure.Reciprocal20.expConstant, Nat.factorial])

theorem power4 : Bound 4 5447 := by
  have hs : Adequate 227 25 2096 := ⟨by decide, by decide, by decide, by decide⟩
  have hq : Enough 4 227 25 := by norm_num [Enough, eps]
  exact next_order power3 hs hq
    (by norm_num [tailCost, Effective.geom,
      ConditionalClosure.Reciprocal20.expConstant, Nat.factorial])

theorem power5 : Bound 5 8035 := by
  have hs : Adequate 282 27 2588 := ⟨by decide, by decide, by decide, by decide⟩
  have hq : Enough 5 282 27 := by norm_num [Enough, eps]
  exact next_order power4 hs hq
    (by norm_num [tailCost, Effective.geom,
      ConditionalClosure.Reciprocal20.expConstant, Nat.factorial])

theorem power6 : Bound 6 11114 := by
  have hs : Adequate 337 29 3079 := ⟨by decide, by decide, by decide, by decide⟩
  have hq : Enough 6 337 29 := by norm_num [Enough, eps]
  exact next_order power5 hs hq
    (by norm_num [tailCost, Effective.geom,
      ConditionalClosure.Reciprocal20.expConstant, Nat.factorial])

theorem power7 : Bound 7 14682 := by
  have hs : Adequate 391 34 3568 := ⟨by decide, by decide, by decide, by decide⟩
  have hq : Enough 7 391 34 := by norm_num [Enough, eps]
  exact next_order power6 hs hq
    (by norm_num [tailCost, Effective.geom,
      ConditionalClosure.Reciprocal20.expConstant, Nat.factorial])

theorem power8 : Bound 8 18740 := by
  have hs : Adequate 446 35 4058 := ⟨by decide, by decide, by decide, by decide⟩
  have hq : Enough 8 446 35 := by norm_num [Enough, eps]
  exact next_order power7 hs hq
    (by norm_num [tailCost, Effective.geom,
      ConditionalClosure.Reciprocal20.expConstant, Nat.factorial])

theorem power9 : Bound 9 23289 := by
  have hs : Adequate 501 37 4549 := ⟨by decide, by decide, by decide, by decide⟩
  have hq : Enough 9 501 37 := by norm_num [Enough, eps]
  exact next_order power8 hs hq
    (by norm_num [tailCost, Effective.geom,
      ConditionalClosure.Reciprocal20.expConstant, Nat.factorial])

theorem power10 : Bound 10 28330 := by
  have hs : Adequate 556 39 5041 := ⟨by decide, by decide, by decide, by decide⟩
  have hq : Enough 10 556 39 := by norm_num [Enough, eps]
  exact next_order power9 hs hq
    (by norm_num [tailCost, Effective.geom,
      ConditionalClosure.Reciprocal20.expConstant, Nat.factorial])

theorem power11 : Bound 11 33858 := by
  have hs : Adequate 610 43 5528 := ⟨by decide, by decide, by decide, by decide⟩
  have hq : Enough 11 610 43 := by norm_num [Enough, eps]
  exact next_order power10 hs hq
    (by norm_num [tailCost, Effective.geom,
      ConditionalClosure.Reciprocal20.expConstant, Nat.factorial])

theorem power12 : Bound 12 39877 := by
  have hs : Adequate 665 45 6019 := ⟨by decide, by decide, by decide, by decide⟩
  have hq : Enough 12 665 45 := by norm_num [Enough, eps]
  exact next_order power11 hs hq
    (by norm_num [tailCost, Effective.geom,
      ConditionalClosure.Reciprocal20.expConstant, Nat.factorial])

#print axioms power12

end CollatzDeltaOne.Positive.Sharp.Energy
end
