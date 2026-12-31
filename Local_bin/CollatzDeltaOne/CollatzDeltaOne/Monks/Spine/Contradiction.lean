import CollatzDeltaOne.Monks.Spine.Density
import CollatzDeltaOne.Monks.Spine.Packing
import CollatzDeltaOne.Monks.Spine.Tree

namespace CollatzDeltaOne.Monks

open CollatzDensity (OrdinaryCollatz OrdinaryTerminates)

set_option autoImplicit false

theorem bad_subset {J N T X : ℕ} (hj : 0 < J)
    (hd : 4*N ≤ J * (indices N T).card) (hscale : J*X ≤ N) (R : ℕ) :
    badPrefix X ⊆ exceptions J N T R := by
  intro h hh
  obtain ⟨hl, hp, hu, hb⟩ := mem_badPrefix.mp hh
  have hsmall := (Nat.mul_le_mul_left J hl).trans hscale
  have hle : h ≤ N := (Nat.le_mul_of_pos_left h hj).trans hsmall
  have hsub : ∀ i ∈ indices N T, i < N := by
    intro i hi
    exact Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  refine Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hle), hp, hu, hsmall,
      many_starts hsub hd hsmall, ?_⟩
  exact fun hw => hb (hitBy_terminates hw)

/-- A single failure at n forces at least 2^(m-u) distinct exceptions
at each dense scale m ≥ u, simultaneously for all output deadlines. -/
theorem obstruction {J n u m T : ℕ} (hj : 0 < J) (hn : BadUnit n)
    (hu : J*n ≤ 16^u) (hm : u ≤ m)
    (hd : 4 * 16^m ≤ J * (indices (16^m) T).card) (R : ℕ) :
    2^m ≤ 2^u * (exceptions J (16^m) T R).card := by
  have hs : J * (16^(m-u) * n) ≤ 16^m := calc
    J * (16^(m-u) * n) = 16^(m-u) * (J*n) := by ring
    _ ≤ 16^(m-u) * 16^u := Nat.mul_le_mul_left _ hu
    _ = 16^m := by rw [← pow_add, Nat.sub_add_cancel hm]
  have hcount := (bad_tree hn (m-u)).trans
    (Finset.card_le_card (bad_subset hj hd hs R))
  calc
    2^m = 2^u * 2^(m-u) := by rw [← pow_add, Nat.add_sub_of_le hm]
    _ ≤ 2^u * (exceptions J (16^m) T R).card := Nat.mul_le_mul_left _ hcount

theorem le_scale (n : ℕ) : n ≤ 16 ^ n :=
  Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.pow_le_pow_left (by decide : 2 ≤ 16) n)

/-- At the chosen input scale, first choose the dense deadline T. Only
then ask CX_arith for its response R. No effective convergence rate is used. -/
theorem no_bad_unit (hd : DenseIndices) (ha : CX_arith)
    {n : ℕ} (hn : BadUnit n) : False := by
  obtain ⟨c, hc, B, hB⟩ := hd
  let J := 4*c
  have hj : 0 < J := Nat.mul_pos (by decide) hc
  let u := J*n
  have hu : J*n ≤ 16^u := le_scale u
  obtain ⟨m, hm, har⟩ := ha J hj (2^u) (Nat.two_pow_pos u) (B+u)
  have hlarge : B ≤ 16^m := (show B ≤ m by omega).trans (le_scale m)
  obtain ⟨T, ht⟩ := hB (16^m) hlarge
  obtain ⟨R, _, hlt⟩ := har T
  have hdense : 4 * 16^m ≤ J * (indices (16^m) T).card := by
    dsimp [J]
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 4 ht
  exact (not_lt_of_ge (obstruction hj hn hu (by omega : u ≤ m) hdense R)) hlt

theorem solve_progression (hd : DenseIndices) (ha : CX_arith) : Progression := by
  intro i
  by_contra hb
  apply no_bad_unit hd ha (n := apTerm i)
  exact ⟨by unfold apTerm; omega, by unfold apTerm; omega, hb⟩

/-- Converse, for calibration of the arithmetic conjecture. If every
start terminates, the output deadline can cover the entire finite prefix. -/
theorem arith_of_collatz (hc : OrdinaryCollatz) : CX_arith := by
  intro J _ k _ m₀
  refine ⟨m₀, le_rfl, ?_⟩
  intro T
  let N := 16 ^ m₀
  obtain ⟨t, ht⟩ := finite_deadline (Finset.Icc 1 N) (fun n => n)
    (fun n hn => hc n (Finset.mem_Icc.mp hn).1)
  let R := max T t
  refine ⟨R, le_max_left _ _, ?_⟩
  have he : exceptions J N T R = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro h hh
    obtain ⟨hN, hpos, _, _, _, hno⟩ := Finset.mem_filter.mp hh
    have hle : h ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hN)
    have hw : hitBy t h := ht h (Finset.mem_Icc.mpr ⟨hpos, hle⟩)
    obtain ⟨a, hat, hae⟩ := (hitBy_iff _ _).mp hw
    exact hno ((hitBy_iff _ _).mpr ⟨a, hat.trans (le_max_right T t), hae⟩)
  change k * (exceptions J N T R).card < 2 ^ m₀
  rw [he, Finset.card_empty, Nat.mul_zero]
  exact Nat.two_pow_pos m₀

end CollatzDeltaOne.Monks
