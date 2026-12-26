import MasterPackage.HardyLittlewood.RoughFourth.Spine.Support

/-!
# Starts sharing a prime divisor

Only the first start is required to carry nonzero mass. For a fixed prime,
the quotient at either shifted entry gives an injection into a finite
interval. Summing these bounds also counts possible overlaps.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace MasterPackage.HardyLittlewood.RoughFourth

def factorsAt (h n : ℕ) : Finset ℕ :=
  n.primeFactors ∪ (n + h).primeFactors

def collides (h n m : ℕ) : Prop :=
  ¬ Disjoint (factorsAt h n) (factorsAt h m)

def badStarts (h X n : ℕ) : Finset ℕ :=
  (Finset.Ioc X (2 * X)).filter (fun m => collides h n m)

theorem joint_rough {h j X n : ℕ}
    (ha : A0 h j X n ≠ 0 ∨ B0 h j X n ≠ 0) :
    ∀ p ∈ factorsAt h n, X < p ^ j := by
  have hk : Keep j X n ∧ Keep j X (n + h) := ha.elim A0_support B0_support
  intro p hp
  rcases Finset.mem_union.mp hp with h₁ | h₂
  · exact hk.1.rough p h₁
  · exact hk.2.rough p h₂

theorem factorsAt_card_le {h j X n : ℕ} (hl : 3 ^ j < X) (hh : h ≤ X)
    (hn : n ∈ Finset.Ioc X (2 * X))
    (ha : A0 h j X n ≠ 0 ∨ B0 h j X n ≠ 0) :
    (factorsAt h n).card ≤ 2 * j := by
  obtain ⟨hc, hc'⟩ := sample_card_le hl hh hn ha
  unfold factorsAt
  exact (Finset.card_union_le _ _).trans (by omega)

private theorem factor_pos {h n p : ℕ} (hp : p ∈ factorsAt h n) : 0 < p := by
  rcases Finset.mem_union.mp hp with h₁ | h₂
  · exact (Nat.mem_primeFactors.mp h₁).1.pos
  · exact (Nat.mem_primeFactors.mp h₂).1.pos

def shiftedMultiples (X p k : ℕ) : Finset ℕ :=
  (Finset.Ioc X (2 * X)).filter (fun m => p ∣ m + k)

theorem shiftedMultiples_bound {X p k : ℕ} (hk : k ≤ X) (hp : 0 < p) :
    (shiftedMultiples X p k).card * p ≤ 3 * X := by
  let q : ℕ → ℕ := fun m => (m + k) / p
  have hq : ∀ m ∈ shiftedMultiples X p k, q m * p = m + k := by
    intro m hm
    exact Nat.div_mul_cancel (Finset.mem_filter.mp hm).2
  have hinj : Set.InjOn q (↑(shiftedMultiples X p k) : Set ℕ) := by
    intro m hm r hr heq
    have hmul : q m * p = q r * p := by rw [heq]
    rw [hq m hm, hq r hr] at hmul
    exact Nat.add_right_cancel hmul
  have hsub : (shiftedMultiples X p k).image q ⊆ Finset.Icc 1 (3 * X / p) := by
    intro a ha
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1
    have heq := hq m hm
    apply Finset.mem_Icc.mpr
    constructor
    · by_contra h
      have hz : q m = 0 := by omega
      rw [hz, zero_mul] at heq
      omega
    · exact (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Nat.card_Icc, Nat.add_sub_cancel] at hc
  exact (Nat.le_div_iff_mul_le hp).mp hc

private def factorStarts (h X p : ℕ) : Finset ℕ :=
  shiftedMultiples X p 0 ∪ shiftedMultiples X p h

private theorem factorStarts_cost {h X p : ℕ} {L ε : ℝ}
    (hh : h ≤ X) (hp : 0 < p) (he : 0 ≤ ε) (hLp : L ≤ ε * (p : ℝ)) :
    L * ((factorStarts h X p).card : ℝ) ≤ 6 * ε * (X : ℝ) := by
  have hc : (factorStarts h X p).card * p ≤ 6 * X := by
    unfold factorStarts
    calc
      _ ≤ ((shiftedMultiples X p 0).card + (shiftedMultiples X p h).card) * p :=
        Nat.mul_le_mul_right p (Finset.card_union_le _ _)
      _ = (shiftedMultiples X p 0).card * p + (shiftedMultiples X p h).card * p :=
        Nat.add_mul _ _ _
      _ ≤ 3 * X + 3 * X := Nat.add_le_add
        (shiftedMultiples_bound (Nat.zero_le X) hp) (shiftedMultiples_bound hh hp)
      _ = 6 * X := by omega
  have hc' : ((factorStarts h X p).card : ℝ) * (p : ℝ) ≤ 6 * (X : ℝ) := by
    exact_mod_cast hc
  calc
    L * ((factorStarts h X p).card : ℝ) ≤
        ε * (p : ℝ) * ((factorStarts h X p).card : ℝ) :=
      mul_le_mul_of_nonneg_right hLp (Nat.cast_nonneg _)
    _ = ε * (((factorStarts h X p).card : ℝ) * (p : ℝ)) := by ring
    _ ≤ ε * (6 * (X : ℝ)) := mul_le_mul_of_nonneg_left hc' he
    _ = 6 * ε * (X : ℝ) := by ring

private theorem badStarts_cover (h X n : ℕ) :
    badStarts h X n ⊆ (factorsAt h n).biUnion (factorStarts h X) := by
  intro m hm
  obtain ⟨hi, hbad⟩ := Finset.mem_filter.mp hm
  change ¬ Disjoint (factorsAt h n) (factorsAt h m) at hbad
  obtain ⟨p, hpn, hpm⟩ := Finset.not_disjoint_iff.mp hbad
  refine Finset.mem_biUnion.mpr ⟨p, hpn, ?_⟩
  apply Finset.mem_union.mpr
  rcases Finset.mem_union.mp hpm with h₁ | h₂
  · left
    have hd : p ∣ m := (Nat.mem_primeFactors.mp h₁).2.1
    exact Finset.mem_filter.mpr ⟨hi, by simpa using hd⟩
  · right
    have hd : p ∣ m + h := (Nat.mem_primeFactors.mp h₂).2.1
    exact Finset.mem_filter.mpr ⟨hi, hd⟩

theorem badStarts_bound {h j X n : ℕ} {L ε : ℝ}
    (hl : 3 ^ j < X) (hh : h ≤ X) (hn : n ∈ Finset.Ioc X (2 * X))
    (ha : A0 h j X n ≠ 0 ∨ B0 h j X n ≠ 0)
    (hL : 0 ≤ L) (he : 0 ≤ ε) (hp : ∀ p : ℕ, X < p ^ j → L ≤ ε * (p : ℝ)) :
    L * ((badStarts h X n).card : ℝ) ≤ 12 * (j : ℝ) * ε * (X : ℝ) := by
  have hcard : (badStarts h X n).card ≤
      ∑ p ∈ factorsAt h n, (factorStarts h X p).card := by
    refine (Finset.card_le_card (badStarts_cover h X n)).trans ?_
    apply Finset.card_biUnion_le
  have hsum : ((badStarts h X n).card : ℝ) ≤
      ∑ p ∈ factorsAt h n, ((factorStarts h X p).card : ℝ) := by
    exact_mod_cast hcard
  have hf : ((factorsAt h n).card : ℝ) ≤ 2 * (j : ℝ) := by
    exact_mod_cast factorsAt_card_le hl hh hn ha
  calc
    L * ((badStarts h X n).card : ℝ) ≤
        L * ∑ p ∈ factorsAt h n, ((factorStarts h X p).card : ℝ) :=
      mul_le_mul_of_nonneg_left hsum hL
    _ = ∑ p ∈ factorsAt h n, L * ((factorStarts h X p).card : ℝ) := by
      rw [Finset.mul_sum]
    _ ≤ ∑ _p ∈ factorsAt h n, 6 * ε * (X : ℝ) := by
      refine Finset.sum_le_sum ?_
      intro p hpn
      exact factorStarts_cost hh (factor_pos hpn) he (hp p (joint_rough ha p hpn))
    _ = ((factorsAt h n).card : ℝ) * (6 * ε * (X : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (j : ℝ)) * (6 * ε * (X : ℝ)) :=
      mul_le_mul_of_nonneg_right hf (by positivity)
    _ = 12 * (j : ℝ) * ε * (X : ℝ) := by ring

end MasterPackage.HardyLittlewood.RoughFourth
