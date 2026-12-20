import New.Exchange.SteepParameters
import New.Exchange.AlgebraicPartDefs

/-!
The choice of ordering and final weight estimates follow New/Exchange/SteepParameters.lean
in the compact GRH proof by Levent Alpöge with Claude, copyright 2026 Anthropic, PBC.
Apache 2.0. See the compact project's NOTICE and LICENSE.

Compute the signed rank correction from three counts. For an initial positive row
all higher rows are positive, so all negative rows are strictly lower.
-/

namespace Data
open Finset

private lemma rankCorrection {α : Type} [Fintype α] {ε : α → ℤˣ} {l : HCParam ε}
    {h : ℝ} (gap : l.HasGap h) (i : α) :
    |l i - 2 * l.lowestKType i| ≤ Fintype.card α ∧
    (ε i = 1 → (∀ j, l i < l j → ε j = 1) →
      l i - 2 * l.lowestKType i =
        (Fintype.card α : ℤ) - 1 - 2 * #{j | l i < l j} - 2 * negCount ε) := by
  have partitionRows (p : α → Prop) [DecidablePred p] :
      #{j | ε i = ε j ∧ p j} + #{j | ε i ≠ ε j ∧ p j} = #{j | p j} := by
    simpa only [filter_filter, and_comm, ne_eq] using
      (univ.filter p).card_filter_add_card_filter_not (fun j ↦ ε i = ε j)
  have above := partitionRows (fun j ↦ l i < l j)
  have below := partitionRows (fun j ↦ l j < l i)
  have total := card_lt_add_card_gt_add_one gap.injective i
  rw [two_mul_lowestKType gap i]
  simp only [twoRho]
  constructor
  · rw [abs_le]
    omega
  intro hi higher
  have empty : #{j | ε i ≠ ε j ∧ l i < l j} = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    have e := (mem_filter.mp hj).2
    exact e.1 (hi.trans (higher j e.2).symm)
  have lower : #{j | ε i ≠ ε j ∧ l j < l i} = negCount ε := by
    rw [negCount, Fintype.card_subtype]
    apply congrArg Finset.card
    ext j
    simp only [mem_filter, mem_univ, true_and]
    have hn : ε i ≠ ε j ↔ ε j = -1 := by rw [hi, ne_comm, Int.units_ne_iff_eq_neg]
    refine ⟨fun hj ↦ hn.mp hj.1, fun hj ↦ ⟨hn.mpr hj, ?_⟩⟩
    rcases lt_trichotomy (l j) (l i) with hlt | heq | hgt
    · exact hlt
    · exact (hn.mpr hj (congrArg ε (gap.injective heq.symm))).elim
    · exact (hn.mpr hj (hi.trans (higher j hgt).symm)).elim
  omega

local grind_pattern w_add_gap_le => D.w a τ, D.w b τ

set_option maxHeartbeats 0 in
lemma steepByRank {P} (D : Data P) (z : Bool) :
    ∃ e : D.InitIndex 0 ⊕ Fin (2 * D.ϱ + 2 + z.toNat) ≃ _,
      ∀ τ, IsSteep (D.gridParam z 0 0 0 τ) (D.w 0 τ) e := by
  let ν : D.GridIndex z 0 0 ≃ _ := D.gridNumber z
  use finSumFinEquiv.trans ((finCongr (by grind [n])).trans ν.symm), fun τ ↦ ?_
  have p x : D.gridSigns z 0 0 0 x = entrySign 0 0 (ν x + 1 - D.k) ∧ D.gridParam z 0 0 0 τ x =
    2 * D.rowParameter τ (ν x) + z.toNat := by cases z <;> aesop
  have : D.w D.h τ ≤ 2 * D.w 0 τ := by grind [(D.nat_le_of_hasLogBound : D.h ^ 2 ≤ D.w 0 τ)]
  have g y : let L := 2 * D.rowParameter τ (ν y) + z.toNat - 2 * (D.gridParam z 0 0 0 τ).lowestKType y
    let N := D.r + z.toNat; |L| ≤ N ∧
    (ν y + 1 < D.k → (D.gridParam z 0 0 0 τ).lowestKType y = 0) := by
    have count : Fintype.card (D.GridIndex z 0 0) = D.r + z.toNat :=
      (Fintype.card_congr ν).trans (Fintype.card_fin _)
    have corr := rankCorrection (D.hasGap_gridParam τ z 0 0) y
    constructor
    · simpa only [count, (p y).2] using corr.1
    intro hy
    have early (x) (hx : (ν x).1 + 1 < D.k) : D.gridSigns z 0 0 0 x = 1 := by
      simp [(p x).1, Nat.sub_eq_zero_of_le hx.le, entrySign_eq]
    have order (x) : D.gridParam z 0 0 0 τ y < D.gridParam z 0 0 0 τ x ↔ ν x < ν y := by
      rw [(p y).2, (p x).2]
      have h : D.rowParameter τ (ν y) < D.rowParameter τ (ν x) ↔ (ν x).1 < (ν y).1 :=
        (D.varsigma_strictAnti τ).lt_iff_gt
      change _ ↔ (ν x).1 < (ν y).1
      omega
    have rank : #{x | D.gridParam z 0 0 0 τ y < D.gridParam z 0 0 0 τ x} = (ν y).1 := by
      rw [← Fin.card_Iio (ν y)]
      apply Finset.card_equiv ν
      intro x
      simp only [mem_filter, mem_univ, true_and, mem_Iio, order]
    have eq := corr.2 (early y hy) fun x hx ↦
      early x (lt_trans (Nat.succ_lt_succ ((order x).mp hx)) hy)
    rw [count, rank, D.card_neg_gridSigns, (p y).2, rowParameter, if_pos hy] at eq
    have hr := D.r_add
    have hm := D.m_eq_two_mul_varrho_add_two
    obtain ⟨k, hk⟩ := D.k_even
    have hz : z.toNat ≤ 1 := by cases z <;> decide
    omega
  constructor <;> simp [StrictAnti, neg_one_pow_eq_ite] <;> norm_cast <;> grind [rowParameter, Bool,
    entrySign_eq]

end Data
