import CollatzDeltaOne.ShortCut.Prefix.main

/-! A finite obstruction to the multiplier 1. This optional module
uses small natural-number segments and no external arithmetic oracle. -/
namespace CollatzDeltaOne.ShortCut.Prefix
open CollatzDensity Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

/-- A zero result records an earlier hit. Otherwise return the endpoint. -/
private def scanUntil : ℕ → ℕ → ℕ
  | 0, n => n
  | t+1, n => if n = 1 then 0 else scanUntil t (C n)

private def Leg (t a b : ℕ) : Prop :=
  ordinaryOrbit t a = b ∧ ∀ k : ℕ, k < t → ordinaryOrbit k a ≠ 1

private theorem leg_of_scan {t a b : ℕ} (h : scanUntil t a = b) (hb : 0 < b) :
    Leg t a b := by
  induction t generalizing a with
  | zero => exact ⟨h,fun k hk => by omega⟩
  | succ t ih =>
    rw [scanUntil] at h
    by_cases ha : a = 1
    · rw [if_pos ha] at h
      omega
    rw [if_neg ha] at h
    obtain ⟨he,hk⟩ := ih h
    constructor
    · change ordinaryOrbit (t+1) a = b
      rw [ordinaryOrbit_add t 1 a] <;> exact he
    · intro k hlt
      cases k with
      | zero => exact ha
      | succ k =>
        change ordinaryOrbit (k+1) a ≠ 1
        rw [ordinaryOrbit_add k 1 a] <;> exact hk k (by omega)

private theorem leg_join {s t a b c : ℕ} (h : Leg s a b) (g : Leg t b c) :
    Leg (s+t) a c := by
  constructor
  · rw [Nat.add_comm s t, ordinaryOrbit_add t s a, h.1, g.1]
  · intro k hk
    by_cases he : k < s
    · exact h.2 k he
    rw [show k = k-s+s by omega, ordinaryOrbit_add (k-s) s a, h.1]
    exact g.2 (k-s) (by omega)

private theorem part_0 : Leg 32 63728127 41859236860 :=
  leg_of_scan (t := 32) (a := 63728127) (b := 41859236860) (by decide) (by decide)

private theorem part_1 : Leg 32 41859236860 127291000553 :=
  leg_of_scan (t := 32) (a := 41859236860) (b := 127291000553) (by decide) (by decide)

private theorem part_2 : Leg 32 127291000553 64513832690 :=
  leg_of_scan (t := 32) (a := 127291000553) (b := 64513832690) (by decide) (by decide)

private theorem part_3 : Leg 32 64513832690 196182035990 :=
  leg_of_scan (t := 32) (a := 64513832690) (b := 196182035990) (by decide) (by decide)

private theorem part_4 : Leg 32 196182035990 99429299732 :=
  leg_of_scan (t := 32) (a := 196182035990) (b := 99429299732) (by decide) (by decide)

private theorem part_5 : Leg 32 99429299732 50392920022 :=
  leg_of_scan (t := 32) (a := 99429299732) (b := 50392920022) (by decide) (by decide)

private theorem part_6 : Leg 32 50392920022 25540221989 :=
  leg_of_scan (t := 32) (a := 50392920022) (b := 25540221989) (by decide) (by decide)

private theorem part_7 : Leg 32 25540221989 12944337005 :=
  leg_of_scan (t := 32) (a := 25540221989) (b := 12944337005) (by decide) (by decide)

private theorem part_8 : Leg 32 12944337005 39362820100 :=
  leg_of_scan (t := 32) (a := 12944337005) (b := 39362820100) (by decide) (by decide)

private theorem part_9 : Leg 32 39362820100 119699572498 :=
  leg_of_scan (t := 32) (a := 39362820100) (b := 119699572498) (by decide) (by decide)

private theorem part_10 : Leg 32 119699572498 363997996396 :=
  leg_of_scan (t := 32) (a := 119699572498) (b := 363997996396) (by decide) (by decide)

private theorem part_11 : Leg 32 363997996396 184482058732 :=
  leg_of_scan (t := 32) (a := 363997996396) (b := 184482058732) (by decide) (by decide)

private theorem part_12 : Leg 32 184482058732 15583249694 :=
  leg_of_scan (t := 32) (a := 184482058732) (b := 15583249694) (by decide) (by decide)

private theorem part_13 : Leg 32 15583249694 7897928051 :=
  leg_of_scan (t := 32) (a := 15583249694) (b := 7897928051) (by decide) (by decide)

private theorem part_14 : Leg 32 7897928051 667140137 :=
  leg_of_scan (t := 32) (a := 7897928051) (b := 667140137) (by decide) (by decide)

private theorem part_15 : Leg 32 667140137 2028726328 :=
  leg_of_scan (t := 32) (a := 667140137) (b := 2028726328) (by decide) (by decide)

private theorem part_16 : Leg 32 2028726328 171367067 :=
  leg_of_scan (t := 32) (a := 2028726328) (b := 171367067) (by decide) (by decide)

private theorem part_17 : Leg 32 171367067 521115227 :=
  leg_of_scan (t := 32) (a := 171367067) (b := 521115227) (by decide) (by decide)

private theorem part_18 : Leg 32 521115227 264112474 :=
  leg_of_scan (t := 32) (a := 521115227) (b := 264112474) (by decide) (by decide)

private theorem part_19 : Leg 32 264112474 133857934 :=
  leg_of_scan (t := 32) (a := 264112474) (b := 133857934) (by decide) (by decide)

private theorem part_20 : Leg 32 133857934 2442315544 :=
  leg_of_scan (t := 32) (a := 133857934) (b := 2442315544) (by decide) (by decide)

private theorem part_21 : Leg 32 2442315544 955111 :=
  leg_of_scan (t := 32) (a := 2442315544) (b := 955111) (by decide) (by decide)

private theorem part_22 : Leg 32 955111 484073 :=
  leg_of_scan (t := 32) (a := 955111) (b := 484073) (by decide) (by decide)

private theorem part_23 : Leg 32 484073 6815 :=
  leg_of_scan (t := 32) (a := 484073) (b := 6815) (by decide) (by decide)

private theorem part_24 : Leg 32 6815 20734 :=
  leg_of_scan (t := 32) (a := 6815) (b := 20734) (by decide) (by decide)

private theorem part_25 : Leg 32 20734 378350 :=
  leg_of_scan (t := 32) (a := 20734) (b := 378350) (by decide) (by decide)

private theorem part_26 : Leg 32 378350 31961 :=
  leg_of_scan (t := 32) (a := 378350) (b := 31961) (by decide) (by decide)

private theorem part_27 : Leg 32 31961 2704 :=
  leg_of_scan (t := 32) (a := 31961) (b := 2704) (by decide) (by decide)

private theorem part_28 : Leg 32 2704 232 :=
  leg_of_scan (t := 32) (a := 2704) (b := 232) (by decide) (by decide)

private theorem part_29 : Leg 21 232 1 :=
  leg_of_scan (t := 21) (a := 232) (b := 1) (by decide) (by decide)

/-- A first hit, including an explicit statement excluding earlier times. -/
theorem first_63728127 :
    ordinaryOrbit 949 63728127 = 1 ∧ ∀ k : ℕ, k < 949 → ordinaryOrbit k 63728127 ≠ 1 := by
  have p0 := part_0
  have p1 := leg_join p0 part_1
  have p2 := leg_join p1 part_2
  have p3 := leg_join p2 part_3
  have p4 := leg_join p3 part_4
  have p5 := leg_join p4 part_5
  have p6 := leg_join p5 part_6
  have p7 := leg_join p6 part_7
  have p8 := leg_join p7 part_8
  have p9 := leg_join p8 part_9
  have p10 := leg_join p9 part_10
  have p11 := leg_join p10 part_11
  have p12 := leg_join p11 part_12
  have p13 := leg_join p12 part_13
  have p14 := leg_join p13 part_14
  have p15 := leg_join p14 part_15
  have p16 := leg_join p15 part_16
  have p17 := leg_join p16 part_17
  have p18 := leg_join p17 part_18
  have p19 := leg_join p18 part_19
  have p20 := leg_join p19 part_20
  have p21 := leg_join p20 part_21
  have p22 := leg_join p21 part_22
  have p23 := leg_join p22 part_23
  have p24 := leg_join p23 part_24
  have p25 := leg_join p24 part_25
  have p26 := leg_join p25 part_26
  have p27 := leg_join p26 part_27
  have p28 := leg_join p27 part_28
  have p29 := leg_join p28 part_29
  exact p29

private theorem missed {n T X : ℕ} (h : ∀ k : ℕ, k ≤ T → ordinaryOrbit k n ≠ 1) :
    n ∉ witnessed X T := by
  intro hn
  obtain ⟨_,k,hk,he⟩ := (mem_witnessed X T n).mp hn
  exact h k (Nat.le_of_lt_succ (mem_range.mp hk)) he

theorem all_obstruction {n r : ℕ} (hn : 0 < n) (hx : n ≤ 2^r)
    (ht : ∀ k : ℕ, k ≤ 32*r → ordinaryOrbit k n ≠ 1) :
    checkBlock allStarts 1 r ≠ true := by
  intro h
  obtain ⟨j,hj,_,hc⟩ := (checkBlock_iff allStarts 1 r).mp h
  rw [one_mul] at hc
  have hs : witnessed (2^j) (32*r) ⊆ Icc 1 (2^j) := by
    unfold witnessed
    exact filter_subset _ _
  have hu : (Icc 1 (2^j : ℕ)).card ≤ (witnessed (2^j) (32*r)).card := by
    rw [Nat.card_Icc]
    unfold allStarts at hc
    omega
  have he := eq_of_subset_of_card_le hs hu
  have hm : n ∈ witnessed (2^j) (32*r) := by
    rw [he]
    exact mem_Icc.mpr ⟨hn,hx.trans (Nat.pow_le_pow_right (by decide) hj)⟩
  exact missed ht hm

private def oddIndex : ℕ ↪ ℕ :=
  ⟨fun i => 2*i+1,fun i j h => by change 2*i+1 = 2*j+1 at h; omega⟩

private theorem odd_mem (n X : ℕ) :
    n ∈ (range X).map oddIndex ↔ n%2=1 ∧ n ≤ 2*X := by
  rw [mem_map]
  constructor
  · rintro ⟨i,hi,he⟩
    rw [mem_range] at hi
    change 2*i+1 = n at he
    omega
  · rintro ⟨ho,hu⟩
    exact ⟨n/2,mem_range.mpr (by omega),by change 2*(n/2)+1 = n; omega⟩

theorem odd_obstruction {n r : ℕ} (ho : n%2=1) (hx : n ≤ 2*2^r)
    (ht : ∀ k : ℕ, k ≤ 32*r → ordinaryOrbit k n ≠ 1) :
    checkBlock oddStarts 1 r ≠ true := by
  intro h
  obtain ⟨j,hj,_,hc⟩ := (checkBlock_iff oddStarts 1 r).mp h
  rw [one_mul] at hc
  let S := (witnessed (2*2^j) (32*r)).filter (fun a => a%2=1)
  have hs : S ⊆ (range (2^j)).map oddIndex := by
    intro a ha
    obtain ⟨hw,hodd⟩ := mem_filter.mp ha
    have hu := (mem_Icc.mp ((mem_witnessed _ _ _).mp hw).1).2
    exact (odd_mem _ _).mpr ⟨hodd,hu⟩
  have hu : ((range (2^j)).map oddIndex).card ≤ S.card := by
    rw [card_map,card_range]
    exact hc
  have he := eq_of_subset_of_card_le hs hu
  have hm : n ∈ S := by
    rw [he]
    exact (odd_mem _ _).mpr ⟨ho,hx.trans (Nat.mul_le_mul_left 2
      (Nat.pow_le_pow_right (by decide) hj))⟩
  exact missed ht (mem_filter.mp hm).1

theorem unit_fails_all : checkBlock allStarts 1 26 ≠ true :=
  all_obstruction (n := 63728127) (r := 26) (by decide) (by decide)
    (fun k hk => first_63728127.2 k (by omega))

theorem unit_fails_odd : checkBlock oddStarts 1 25 ≠ true :=
  odd_obstruction (n := 63728127) (r := 25) (by decide) (by decide)
    (fun k hk => first_63728127.2 k (by omega))

theorem necessary_multiplier {m : ℕ} (hm : 0 < m)
    (h : (∀ r : ℕ, checkBlock allStarts m r = true) ∨
         (∀ r : ℕ, checkBlock oddStarts m r = true)) : 2 ≤ m := by
  by_contra hn
  have he : m = 1 := by omega
  subst m
  rcases h with ha | ho
  · exact unit_fails_all (ha 26)
  · exact unit_fails_odd (ho 25)

/-- The two tests use one multiplier. The first possible value is 2,
and no assertion is made that this value suffices at all scales. -/
theorem positive_iff_joint_from_two :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY ↔
      ∃ m : ℕ, 2 ≤ m ∧ ∀ r : ℕ,
        checkBlock allStarts m r = true ∧ checkBlock oddStarts m r = true := by
  rw [positive_joint]
  constructor
  · rintro ⟨m,hm,h⟩
    exact ⟨m,necessary_multiplier hm (Or.inl (fun r => (h r).1)),h⟩
  · rintro ⟨m,hm,h⟩
    exact ⟨m,by omega,h⟩

end CollatzDeltaOne.ShortCut.Prefix
