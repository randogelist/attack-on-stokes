import CollatzDeltaOne.Positive.LadderStep

/-! Rational certificates for the twelve coefficient orders. The exponents in
the conclusion of each stage add, since the preceding stage is available
throughout the range below its successor's cutoff. -/
noncomputable section
namespace CollatzDeltaOne.Positive.Sharp.Ladder
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1100

theorem order1 : Bound 1 17117 := by
  have hs : Scale 477 17117 :=
    ⟨by decide, by decide, by decide,
      block 570200 2 34 28 55 604 17117 (by decide)
        (by norm_num [win]) (by norm_num [win])⟩
  have hq : Quota 1 238 := quota 1 4 10 (by norm_num [epsilon])
  exact raise_order (M := 238) (U := 17117) initial hs hq
    (by norm_num [Effective.outsideCost, Effective.geom,
      ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]) (by decide)

theorem order2 : Bound 2 53196 := by
  have hs : Scale 953 36079 :=
    ⟨by decide, by decide, by decide,
      block 570200 6 50 38 133 942 36079 (by decide)
        (by norm_num [win]) (by norm_num [win])⟩
  have hq : Quota 2 476 := quota 2 8 20 (by norm_num [epsilon])
  exact raise_order (M := 476) (U := 36079) order1 hs hq
    (by norm_num [Effective.outsideCost, Effective.geom,
      ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]) (by decide)

theorem order3 : Bound 3 108923 := by
  have hs : Scale 1427 55727 :=
    ⟨by decide, by decide, by decide,
      block 570200 19 45 63 389 876 55727 (by decide)
        (by norm_num [win]) (by norm_num [win])⟩
  have hq : Quota 3 713 := quota 3 12 29 (by norm_num [epsilon])
  exact raise_order (M := 713) (U := 55727) order2 hs hq
    (by norm_num [Effective.outsideCost, Effective.geom,
      ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]) (by decide)

theorem order4 : Bound 4 184802 := by
  have hs : Scale 1901 75879 :=
    ⟨by decide, by decide, by decide,
      block 570200 30 46 82 617 916 75879 (by decide)
        (by norm_num [win]) (by norm_num [win])⟩
  have hq : Quota 4 950 := quota 4 16 38 (by norm_num [epsilon])
  exact raise_order (M := 950) (U := 75879) order3 hs hq
    (by norm_num [Effective.outsideCost, Effective.geom,
      ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]) (by decide)

theorem order5 : Bound 5 281284 := by
  have hs : Scale 2377 96482 :=
    ⟨by decide, by decide, by decide,
      block 570200 2 27 176 60 547 96482 (by decide)
        (by norm_num [win]) (by norm_num [win])⟩
  have hq : Quota 5 1188 := quota 5 20 48 (by norm_num [epsilon])
  exact raise_order (M := 1188) (U := 96482) order4 hs hq
    (by norm_num [Effective.outsideCost, Effective.geom,
      ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]) (by decide)

theorem order6 : Bound 6 398576 := by
  have hs : Scale 2851 117292 :=
    ⟨by decide, by decide, by decide,
      block 570200 4 37 154 102 760 117292 (by decide)
        (by norm_num [win]) (by norm_num [win])⟩
  have hq : Quota 6 1425 := quota 6 25 0 (by norm_num [epsilon])
  exact raise_order (M := 1425) (U := 117292) order5 hs hq
    (by norm_num [Effective.outsideCost, Effective.geom,
      ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]) (by decide)

theorem order7 : Bound 7 537016 := by
  have hs : Scale 3327 138440 :=
    ⟨by decide, by decide, by decide,
      block 570200 4 50 133 103 1039 138440 (by decide)
        (by norm_num [win]) (by norm_num [win])⟩
  have hq : Quota 7 1663 := quota 7 29 10 (by norm_num [epsilon])
  exact raise_order (M := 1663) (U := 138440) order6 hs hq
    (by norm_num [Effective.outsideCost, Effective.geom,
      ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]) (by decide)

theorem order8 : Bound 8 696827 := by
  have hs : Scale 3801 159811 :=
    ⟨by decide, by decide, by decide,
      block 570200 18 48 158 397 1008 159811 (by decide)
        (by norm_num [win]) (by norm_num [win])⟩
  have hq : Quota 8 1900 := quota 8 33 19 (by norm_num [epsilon])
  exact raise_order (M := 1900) (U := 159811) order7 hs hq
    (by norm_num [Effective.outsideCost, Effective.geom,
      ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]) (by decide)

theorem order9 : Bound 9 878087 := by
  have hs : Scale 4277 181260 :=
    ⟨by decide, by decide, by decide,
      block 570200 0 47 182 20 995 181260 (by decide)
        (by norm_num [win]) (by norm_num [win])⟩
  have hq : Quota 9 2138 := quota 9 37 29 (by norm_num [epsilon])
  exact raise_order (M := 2138) (U := 181260) order8 hs hq
    (by norm_num [Effective.outsideCost, Effective.geom,
      ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]) (by decide)

theorem order10 : Bound 10 1080966 := by
  have hs : Scale 4751 202879 :=
    ⟨by decide, by decide, by decide,
      block 570200 46 48 197 1001 1024 202879 (by decide)
        (by norm_num [win]) (by norm_num [win])⟩
  have hq : Quota 10 2375 := quota 10 41 38 (by norm_num [epsilon])
  exact raise_order (M := 2375) (U := 202879) order9 hs hq
    (by norm_num [Effective.outsideCost, Effective.geom,
      ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]) (by decide)

theorem order11 : Bound 11 1305669 := by
  have hs : Scale 5227 224703 :=
    ⟨by decide, by decide, by decide,
      block 570200 12 46 227 277 988 224703 (by decide)
        (by norm_num [win]) (by norm_num [win])⟩
  have hq : Quota 11 2613 := quota 11 45 48 (by norm_num [epsilon])
  exact raise_order (M := 2613) (U := 224703) order10 hs hq
    (by norm_num [Effective.outsideCost, Effective.geom,
      ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]) (by decide)

theorem order12 : Bound 12 1552261 := by
  have hs : Scale 5701 246592 :=
    ⟨by decide, by decide, by decide,
      block 570200 34 49 232 754 1059 246592 (by decide)
        (by norm_num [win]) (by norm_num [win])⟩
  have hq : Quota 12 2850 := quota 12 50 0 (by norm_num [epsilon])
  exact raise_order (M := 2850) (U := 246592) order11 hs hq
    (by norm_num [Effective.outsideCost, Effective.geom,
      ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]) (by decide)

#print axioms order12
end CollatzDeltaOne.Positive.Sharp.Ladder
end
