import New.Exchange.GridParameters
import New.Exchange.AlgebraicPartDefs

/-!
Adapted from New/Exchange/GridParameters.lean of the compact GRH proof by
Levent Alpöge with Claude, copyright 2026 Anthropic, PBC. Apache 2.0.
See the compact project's NOTICE and LICENSE.

The rank of a row determines its position relative to the centres of
the negative blocks. Every row of negative sign misses the entire interval
of ranks occupied by those blocks, so a full step between centres is
available in addition to the half-gap estimate.
-/

namespace Data
open Fintype Function Finset BlockIndex

private lemma signOutsideBlock (o j a : ℕ) (hs : entrySign o j a ≠ 1) :
    a < o ∨ o + j < a := by
  by_contra h
  have he : (o + a + min (a - o) j) % 2 ≠ 1 := by omega
  exact hs (by rw [entrySign_eq, if_neg he])

variable {P} (D : Data P) (τ : D.Φ)

private lemma weightStep (a b : ℕ) (hlt : a < b) :
    D.w a τ + D.h ≤ D.w b τ := by
  have h := D.w_add_gap_le τ a b hlt
  split at h <;> omega

private lemma centreOrder (a b : ℕ) :
    a = b ∨ D.w a τ + D.t < D.w b τ ∨ D.w b τ + D.t < D.w a τ := by
  have ht := D.k_add_t_add_one_le_h₂
  have hh : D.h = 2 * D.h₂ := rfl
  rcases lt_trichotomy a b with h | h | h
  · have := weightStep D τ a b h
    omega
  · exact Or.inl h
  · have := weightStep D τ b a h
    omega

/-- Crossing a rank moves the row parameter by at least one full gap. -/
private lemma rowRankStep (a b : ℕ) (hlt : a + 1 - D.k < b + 1 - D.k) :
    (D.h : ℤ) ≤ D.rowParameter τ a - D.rowParameter τ b := by
  have lo := D.varsigma_add_w_gap (b + 1 - D.k) τ a
  rw [if_pos (show a < D.posRank (b + 1 - D.k) by unfold posRank; omega)] at lo
  have step := weightStep D τ (b + 1 - D.k) (b + 2 - D.k) (by omega)
  have rb : D.rowParameter τ b = (D.h₂ : ℤ) - D.w (b + 2 - D.k) τ := by
    rw [rowParameter, if_neg (show ¬ b + 1 < D.k by omega)]
  rw [rb]
  omega

private lemma rowPairGap (o j a b : ℕ)
    (hs : entrySign o j (a + 1 - D.k) ≠ entrySign o j (b + 1 - D.k)) :
    2 * (D.h : ℤ) ≤ |2 * D.rowParameter τ a - 2 * D.rowParameter τ b| := by
  have hn : a + 1 - D.k ≠ b + 1 - D.k := fun e => hs (congrArg (entrySign o j) e)
  rw [le_abs]
  rcases lt_or_gt_of_ne hn with h | h
  · have := rowRankStep D τ a b h
    omega
  · have := rowRankStep D τ b a h
    omega

/-- All positive blocks lie above all the rows. -/
private lemma aboveRows (a l b : ℕ) (hb : b ≤ D.t) :
    2 * D.rowParameter τ a + 2 * (D.h : ℤ) ≤
      2 * (D.w (l + 1) τ : ℤ) + D.t - 1 - 2 * b := by
  have ht := D.k_add_t_add_one_le_h₂
  have hw : D.h₂ ≤ D.w 0 τ := by unfold w; omega
  have step := weightStep D τ 0 (l + 1) (Nat.succ_pos _)
  have hw' : D.h₂ ≤ D.w (a + 2 - D.k) τ := by unfold w; omega
  rw [rowParameter]
  split <;> omega

/-- A row never meets a negative block. For a negative row the nearest
block is at least one step further away. -/
private lemma negativeBlock (o j a l b z : ℕ) (hl : l < j) (hb : b + z < D.t) :
    let v := (D.t : ℤ) - 1 - 2 * ((D.w (l + 1 + o) τ : ℤ) + z) - 2 * b
    2 * D.rowParameter τ a ≠ v ∧
      (entrySign o j (a + 1 - D.k) ≠ 1 →
        2 * (D.h : ℤ) ≤ |2 * D.rowParameter τ a - v|) := by
  dsimp only
  have ht := D.k_add_t_add_one_le_h₂
  constructor
  · have h := D.varsigma_add_w_gap (l + 1 + o) τ a
    split at h <;> omega
  intro hs
  rw [le_abs]
  rcases signOutsideBlock o j (a + 1 - D.k) hs with h | h
  · have lo := D.varsigma_add_w_gap o τ a
    rw [if_pos (show a < D.posRank o by unfold posRank; omega)] at lo
    have := weightStep D τ o (l + 1 + o) (by omega)
    omega
  · have hi := D.varsigma_add_w_gap (o + j + 1) τ a
    rw [if_neg (show ¬ a < D.posRank (o + j + 1) by unfold posRank; omega)] at hi
    have := weightStep D τ (l + 1 + o) (o + j + 1) (by omega)
    omega

attribute [local grind] Bool rowParameter sum_range_zero sum_range_succ
attribute [local grind norm] ite_mul card_gridIndex
attribute [local typevec] gridParam gridSigns ite_odd_eq_sub_emod entrySign_eq pairSign
  Equiv.apply_symm_apply Sum.elim Pi.one_apply Injective ite_mul neg_mul one_mul Bool.cond_true
  Bool.cond_false IsMatchedPair FockDualPair.centredParam gridWeight Pi.neg_apply

set_option maxHeartbeats 0 in
lemma gapByOrder (z : Bool) (i j : ℕ) (o := 0)
    (H : o = 0 ∨ i = 0 := by simp) : (D.gridParam z o i j τ).HasGap D.h := by
  have par : ∀ x, Even (D.gridParam z o i j τ x + Fintype.card (D.GridIndex z i j) - 1) := by
    norm_cast <;> push_cast [typevec, reindex_equiv D.gridBlockEquiv.symm, Sum.forall,
      Int.even_iff] <;> grind -ring (splits := 60) [D.card_gridIndex_mod_two z i j]
  let base (x : D.GridIndex z i j) : ℤ :=
    (D.gridBlockEquiv x).elim (Sum.elim (2 * D.rowParameter τ ·.1)
      fun (l, b) ↦ 2 * D.w (l + 1) τ + D.t - 1 - 2 * b)
      fun (l, b) ↦ D.t - 1 - 2 * (D.w (l + 1 + o) τ + z.toNat) - 2 * b
  let shift : ℤ := bif z then 1 else -(((j + i : ℕ) : ℤ) % 2)
  have atEntry (x : D.GridIndex z i j) : D.gridParam z o i j τ x = base x + shift := by
    change (bif z then base x + 1 else ite ((j + i) % 2 = 1) (base x - 1) (base x)) = _
    rw [ite_odd_eq_sub_emod]
    unfold shift
    cases z <;> simp only [Bool.cond_true, Bool.cond_false, sub_eq_add_neg]
  have hz : z.toNat ≤ 1 := by cases z <;> decide
  have ht := D.k_add_t_add_one_le_h₂
  have hh : D.h = 2 * D.h₂ := rfl
  have cancel (a b c : ℤ) : a + c - (b + c) = a - b := by omega
  have cancelEq (a b c : ℤ) : a + c = b + c ↔ a = b := by omega
  have both (x y : D.GridIndex z i j) :
      (D.gridParam z o i j τ x = D.gridParam z o i j τ y →
        D.gridBlockEquiv x = D.gridBlockEquiv y) ∧
      (D.gridSigns z o i j x ≠ D.gridSigns z o i j y →
        2 * (D.h : ℤ) ≤ |D.gridParam z o i j τ x - D.gridParam z o i j τ y|) := by
    rw [atEntry, atEntry, cancelEq, cancel]
    unfold base gridSigns
    generalize D.gridBlockEquiv x = X
    generalize D.gridBlockEquiv y = Y
    rcases X with (a | ⟨l, b⟩) | ⟨l, b⟩ <;>
      rcases Y with (a' | ⟨l', b'⟩) | ⟨l', b'⟩ <;>
      dsimp only [Sum.elim, Pi.one_apply]
    · refine ⟨fun e ↦ ?_, rowPairGap D τ o j a a'⟩
      have hrow : D.rowParameter τ a = D.rowParameter τ a' := by omega
      have eq : a = a' := Fin.ext ((D.varsigma_strictAnti τ).injective hrow)
      rw [eq]
    · have h := aboveRows D τ a l' b' (by omega)
      exact ⟨fun e ↦ by omega, fun _ ↦ by rw [le_abs]; omega⟩
    · have h := negativeBlock D τ o j a l' b' z.toNat l'.isLt (by omega)
      exact ⟨fun e ↦ (h.1 e).elim, h.2⟩
    · have h := aboveRows D τ a' l b (by omega)
      exact ⟨fun e ↦ by omega, fun _ ↦ by rw [le_abs]; omega⟩
    · refine ⟨fun e ↦ ?_, fun h ↦ (h rfl).elim⟩
      have step := centreOrder D τ (l + 1) (l' + 1)
      have eq : l = l' := by apply Fin.ext; omega
      subst l'
      have eb : b = b' := by apply Fin.ext; omega
      rw [eb]
    · have lo := weightStep D τ 0 (l + 1) (by omega)
      have hi := weightStep D τ 0 (l' + 1 + o) (by omega)
      exact ⟨fun e ↦ by omega, fun h ↦ (h rfl).elim⟩
    · have h := negativeBlock D τ o j a' l b z.toNat l.isLt (by omega)
      exact ⟨fun e ↦ (h.1 e.symm).elim, fun hs ↦ by rw [abs_sub_comm]; exact h.2 hs.symm⟩
    · have lo := weightStep D τ 0 (l' + 1) (by omega)
      have hi := weightStep D τ 0 (l + 1 + o) (by omega)
      exact ⟨fun e ↦ by omega, fun h ↦ (h rfl).elim⟩
    · refine ⟨fun e ↦ ?_, fun h ↦ (h rfl).elim⟩
      have step := centreOrder D τ (l + 1 + o) (l' + 1 + o)
      have eq : l = l' := by apply Fin.ext; omega
      subst l'
      have eb : b = b' := by apply Fin.ext; omega
      rw [eb]
  refine ⟨fun {x y} h ↦ D.gridBlockEquiv.injective ((both x y).1 h), par, ?_⟩
  intro x y he
  exact_mod_cast (both x y).2 he

end Data
