import New.Exchange.GridParameters

/-!
The forward arrow adapts New/Exchange/GridParameters.lean from the compact
GRH project by Levent Alpöge with Claude, copyright 2026 Anthropic, PBC.
Apache 2.0. See the compact project's NOTICE and LICENSE.

Exchanging the grids negates the two centred parameters and switches their
positions. This gives the return arrow from the same matching witnesses.
-/

namespace Data
open Fintype Function Finset BlockIndex

private lemma reverseEdge {R C : Type} [Fintype R] [Fintype C]
    {s : C → ℤˣ} {t : R → ℤˣ} {a b : ℤ} {u : HCParam t} {v : HCParam s}
    (h : IsMatch (.std t s a (-b)) u (-v)) :
    IsMatch (.std s t b (-a)) v (-u) := by
  let T := FockDualPair.std t s a (-b)
  let U := FockDualPair.std s t b (-a)
  have leftEq (c : C) : U.centredParam v c = -T.swap.centredParam (-v) c := by
    change v c - 2 * b + (card R : ℤ) = -(-v c - 2 * (-b + (card R : ℤ)) + (card R : ℤ))
    ring
  have rightEq (r : R) : U.swap.centredParam (-u) r = -T.centredParam u r := by
    change -u r - 2 * (-a + (card C : ℤ)) + (card C : ℤ) = -(u r - 2 * a + (card C : ℤ))
    ring
  have flipPair (r : R) (c : C) (q : T.IsMatchedPair u (-v) r c) :
      U.IsMatchedPair v (-u) c r := by
    have signs : U.varSign (c, r) = T.varSign (r, c) := by
      change (1 : ℤˣ) * s c * t r = 1 * t r * s c
      rw [one_mul, one_mul, mul_comm]
    constructor
    · rw [leftEq, rightEq, neg_neg, q.1]
    · rw [leftEq, ← q.1, signs, abs_sub_comm]
      exact q.2
  change IsMatch U v (-u)
  refine ⟨?_, h.gap.neg, ?_, ?_⟩
  · simpa only [neg_neg] using h.gap'.neg
  · intro c
    rcases h.right c with ⟨r, q⟩ | q
    · exact Or.inl ⟨r, flipPair r c q⟩
    · right
      rw [leftEq, abs_neg]
      exact q
  · intro r
    rcases h.left r with ⟨c, q⟩ | q
    · exact Or.inl ⟨c, flipPair r c q⟩
    · right
      rw [rightEq, abs_neg]
      exact q

attribute [local grind] Bool rowParameter sum_range_zero sum_range_succ
attribute [local grind norm] ite_mul card_gridIndex
local grind_pattern w_add_gap_le => D.w a τ, D.w b τ
attribute [local typevec] gridParam gridSigns ite_odd_eq_sub_emod entrySign_eq pairSign
  Equiv.apply_symm_apply Sum.elim Pi.one_apply Injective ite_mul neg_mul one_mul Bool.cond_true
  Bool.cond_false IsMatchedPair FockDualPair.centredParam gridWeight Pi.neg_apply

set_option maxHeartbeats 0 in
lemma arrowBySymmetry {j : ℕ} {P} (D : Data P) {i : ℕ} z (h : i + j < D.m) :
    let δ n τ := card (D.GridIndex z 0 n) - D.gridWeight (!z) (0 + i) (D.GridIndex z 0 n) τ
    let Q o j o' j' := ParamsCorrespond (δ j) (δ j') (-D.gridParam z o 0 j) (-D.gridParam z o' 0 j')
      (D.gridSigns z o 0 j) (D.gridSigns z o' 0 j')
    Q (i + 1) j i (j + 1) ∧ Q i (j + 1) (i + 1) j := by
  intro δ Q
  have g o := D.paramsCorrespond_grid false z o 0 j rfl
  have f : Q (i + 1) j i (j + 1) := by
    dsimp only [Q, δ]
    refine fun _ ↦ ⟨(g ..).1.neg, (g ..).2.neg, ?_, ?_⟩
    all_goals
      simp_rw [reindex_equiv D.gridBlockEquiv.symm]
      use Sum.rec (Sum.rec (.inl ⟨.inl <| .inl ·, ?_⟩) nofun)
        (fun (l, y) ↦ (em _).imp (⟨.inr ⟨.rev ⟨l.rev, ·⟩, y⟩, ?_⟩) ?_)
        <;> push_cast [typevec, apply_ite Units.val]
        <;> grind -linarith [D.card_gridIndex_mod_two z 0 j]
  exact ⟨f, fun τ ↦ reverseEdge (f τ)⟩

end Data
