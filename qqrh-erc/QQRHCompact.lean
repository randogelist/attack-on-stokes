import QQRH_PartB.Spine.AbelReduction
import QQRH_PartB.Spine.BudgetMain
import QQRH_PartB.Spine.TermProof
import RHNative.ZeroExclusion
import RHMaster.QQRHClosure
import PrimeRootInfinitude


/- The following five replacements are the project's grid lemmas.
   Only their callers are specialized, using the checked substitution
   stage of rh-red/prime-root/PrimeRootPacking.lean and its Bridge. -/
-- Adapted from rh-red/prime-root/RHRedPrimeRoot/GridBound.lean.
/-!
The coordinate formulas come from New/Exchange/GridParameters.lean in
the compact GRH proof by Levent Alpöge with Claude, copyright 2026
Anthropic, PBC. Apache 2.0. See the compact project's NOTICE and LICENSE.

Bound the unshifted entry in units of the final centre. The shift is at
most one in absolute value, independently of the kind of entry.
-/

namespace Data

private lemma shiftedGridBound {W B : ℕ} (z : Bool) (n : ℕ) {y : ℤ}
    (hw : 1 ≤ W) (hb : 10 * W ≤ B)
    (hy : -(8 * (W : ℤ)) ≤ y ∧ y ≤ 8 * (W : ℤ)) :
    |(bif z then y + 1 else ite (n % 2 = 1) (y - 1) y)| ≤ (B : ℤ) := by
  rw [abs_le]
  cases z
  · simp only [Bool.cond_false]
    split <;> omega
  · simp only [Bool.cond_true]
    omega

variable {j : ℕ} {P} (D : Data P) {z : Bool} {i : ℕ} (τ : D.Φ)

set_option maxHeartbeats 0 in
/-- A single final weight controls both block signs and every row. -/
lemma absByCentres : i ≤ D.m → j ≤ D.m → ∀ x,
    |D.gridParam z 0 i j τ x| ≤ ⌈20 * D.b⌉₊ := by
  have hb : 10 * D.w (2 * D.m) τ ≤ ⌈20 * D.b⌉₊ := by
    rify
    grind [Nat.le_ceil, w_le_two_mul_b]
  let W := D.w (2 * D.m) τ
  have ht := D.k_add_t_add_one_le_h₂
  have hw : D.h₂ ≤ W := by unfold W w; omega
  have mono (l : ℕ) (hl : l ≤ 2 * D.m) : D.w l τ ≤ W := by
    unfold W w
    gcongr
  intro hi hj x
  have hz : z.toNat ≤ 1 := by cases z <;> decide
  dsimp only [gridParam]
  refine shiftedGridBound (W := W) z (j + i) (by omega) hb ?_
  generalize D.gridBlockEquiv x = X
  rcases X with (a | ⟨l, b⟩) | ⟨l, b⟩ <;> dsimp only [Sum.elim]
  · have hr := D.r_add
    have hm := D.k_le_r
    have ha := mono (a.val + 2 - D.k) (by omega)
    rw [rowParameter]
    split <;> omega
  · have hl := mono (l.val + 1) (by omega)
    omega
  · have hl := mono (l.val + 1 + 0) (by omega)
    omega

end Data

-- Adapted from rh-red/prime-root/RHRedPrimeRoot/GridGap.lean.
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
  rw [← mul_sub, abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by decide : (0 : ℤ) ≤ 2)
  rcases lt_or_gt_of_ne hn with h | h
  · exact (rowRankStep D τ a b h).trans (le_abs_self _)
  · rw [abs_sub_comm]
    exact (rowRankStep D τ b a h).trans (le_abs_self _)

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
    (_H : o = 0 ∨ i = 0 := by simp) : (D.gridParam z o i j τ).HasGap D.h := by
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
  -- The entry is even before shifting. Only the common shift depends
  -- on the parity of the grid size.
  have correction : (shift + (Fintype.card (D.GridIndex z i j) : ℤ) - 1) % 2 = 0 := by
    have hc := D.card_gridIndex_mod_two z i j
    unfold shift
    cases z
    · rw [if_neg (by decide : ¬ false = true)] at hc
      rw [Bool.cond_false]
      omega
    · rw [if_pos (rfl : true = true)] at hc
      rw [Bool.cond_true]
      omega
  have par (x : D.GridIndex z i j) :
      Even (D.gridParam z o i j τ x + Fintype.card (D.GridIndex z i j) - 1) := by
    have evenBase : base x % 2 = 0 := by
      obtain ⟨k, hk⟩ := D.t_odd
      unfold base
      generalize D.gridBlockEquiv x = X
      rcases X with (a | ⟨l, b⟩) | ⟨l, b⟩ <;> dsimp only [Sum.elim] <;> omega
    rw [atEntry, Int.even_iff, add_assoc, add_sub_assoc, Int.add_emod, evenBase, correction] <;> rfl
  have hz : z.toNat ≤ 1 := by cases z <;> decide
  have ht := D.k_add_t_add_one_le_h₂
  have hh : D.h = 2 * D.h₂ := rfl
  have hStepPos : (0 : ℤ) < 2 * D.h := by omega
  have separated {a b : ℤ} (hab : a + 2 * (D.h : ℤ) ≤ b) :
      a ≠ b ∧ 2 * (D.h : ℤ) ≤ |a - b| := by
    refine ⟨((lt_add_of_pos_right a hStepPos).trans_le hab).ne, ?_⟩
    rw [abs_sub_comm]
    exact (le_sub_iff_add_le'.mpr hab).trans (le_abs_self _)
  have mixed (l b l' b' : ℕ) (hb : b ≤ D.t) :
      2 * (D.w (l + 1) τ : ℤ) + D.t - 1 - 2 * b ≠
        (D.t : ℤ) - 1 - 2 * ((D.w (l' + 1 + o) τ : ℤ) + z.toNat) - 2 * b' := by
    have lo := weightStep D τ 0 (l + 1) (Nat.succ_pos _)
    omega
  have offset {v : ℤ} {b b' : ℕ} (e : v - 2 * b = v - 2 * b') : b = b' := by
    omega
  have both (x y : D.GridIndex z i j) :
      (D.gridParam z o i j τ x = D.gridParam z o i j τ y →
        D.gridBlockEquiv x = D.gridBlockEquiv y) ∧
      (D.gridSigns z o i j x ≠ D.gridSigns z o i j y →
        2 * (D.h : ℤ) ≤ |D.gridParam z o i j τ x - D.gridParam z o i j τ y|) := by
    rw [atEntry, atEntry, add_right_cancel_iff, add_sub_add_right_eq_sub]
    unfold base gridSigns
    generalize D.gridBlockEquiv x = X
    generalize D.gridBlockEquiv y = Y
    rcases X with (a | ⟨l, b⟩) | ⟨l, b⟩ <;>
      rcases Y with (a' | ⟨l', b'⟩) | ⟨l', b'⟩ <;>
      dsimp only [Sum.elim, Pi.one_apply]
    · refine ⟨fun e ↦ ?_, rowPairGap D τ o j a a'⟩
      have hrow : D.rowParameter τ a = D.rowParameter τ a' :=
        mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) e
      have eq : a = a' := Fin.ext ((D.varsigma_strictAnti τ).injective hrow)
      rw [eq]
    · have h := aboveRows D τ a l' b' (by omega)
      exact ⟨fun e ↦ ((separated h).1 e).elim, fun _ ↦ (separated h).2⟩
    · have h := negativeBlock D τ o j a l' b' z.toNat l'.isLt (by omega)
      exact ⟨fun e ↦ (h.1 e).elim, h.2⟩
    · have h := aboveRows D τ a' l b (by omega)
      exact ⟨fun e ↦ ((separated h).1 e.symm).elim, fun _ ↦ by rw [abs_sub_comm]; exact (separated h).2⟩
    · refine ⟨fun e ↦ ?_, fun h ↦ (h rfl).elim⟩
      have step := centreOrder D τ (l + 1) (l' + 1)
      have eq : l = l' := by apply Fin.ext; omega
      subst l'
      have eb : b = b' := Fin.ext (offset e)
      rw [eb]
    · exact ⟨fun e ↦ (mixed l b l' b' (by omega) e).elim, fun h ↦ (h rfl).elim⟩
    · have h := negativeBlock D τ o j a' l b z.toNat l.isLt (by omega)
      exact ⟨fun e ↦ (h.1 e.symm).elim, fun hs ↦ by rw [abs_sub_comm]; exact h.2 hs.symm⟩
    · exact ⟨fun e ↦ (mixed l' b' l b (by omega) e.symm).elim, fun h ↦ (h rfl).elim⟩
    · refine ⟨fun e ↦ ?_, fun h ↦ (h rfl).elim⟩
      have step := centreOrder D τ (l + 1 + o) (l' + 1 + o)
      have eq : l = l' := by apply Fin.ext; omega
      subst l'
      have eb : b = b' := Fin.ext (offset e)
      rw [eb]
  refine ⟨fun {x y} h ↦ D.gridBlockEquiv.injective ((both x y).1 h), par, ?_⟩
  intro x y he
  exact_mod_cast (both x y).2 he

end Data

-- Adapted from rh-red/prime-root/RHRedPrimeRoot/GridFurther.lean.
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
    have corr := rankCorrection (D.gapByOrder τ z 0 0) y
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

-- Adapted from rh-red/prime-root/RHRedPrimeRoot/Interlace.lean.
/-!
The base case and reindexing follow New/Exchange/GridParameters.lean
in the compact GRH proof by Levent Alpöge with Claude, copyright 2026
Anthropic, PBC. Apache 2.0. See the compact project's NOTICE and LICENSE.

Separate the arithmetic of one progression from the grid induction.
-/

namespace Data
open Fintype Function Finset BlockIndex

attribute [local grind] Bool rowParameter sum_range_zero sum_range_succ
attribute [local grind norm] ite_mul card_gridIndex
local grind_pattern w_add_gap_le => D.w a τ, D.w b τ

/-- Extending a progression by one increases its clipped count by at most
one. It increases by one below the lower cutoff and by zero above the upper. -/
private lemma clipIncrement (x n a lo hi : ℤ)
    (hn : 0 ≤ n) (hl : lo ≤ a - 2 * n) (hu : a ≤ hi) :
    let count (k y : ℤ) := max 0 (min k ((y - x) / 2))
    let diff := count (n + 1) (a + 1) - count n a
    (if x < lo then 1 else 0) ≤ diff ∧ diff ≤ (if x < hi then 1 else 0) := by
  dsimp only
  split_ifs <;> omega

set_option maxHeartbeats 0 in
lemma interlaceByCounts {P} (D : Data P) (τ : D.Φ) x :
    (#{j | x < -D.gridParam true 0 D.m D.m τ j} -
      #{i | x < D.gridParam false 0 D.m D.m τ i} : ℤ) ∈ Icc 0 1 := by
  let φ y : ℤ := ite (x < y) 1 0; let g n y := max 0 (min n ((y - x) / 2))
  have C A n : ∑ i ∈ range n, φ (A - 2 * i) = g n (A + 1) ∧ ∑ i ∈ range n, φ (-1 + -(A - 2 * i)) =
      g n (2 * n - A - 2) := by induction n <;> grind -funext
  apply (by grind : ∀ s, Icc (φ s) (φ (-1 + -s)) ⊆ _) (2 * D.rowParameter τ D.r)
  push_cast [card_filter]; show ∑ _, φ _ - ∑ _, φ _ ∈ _
  simp [reindex_equiv D.gridBlockEquiv.symm, gridParam, sum_prod_type,
    sum_fin_eq_sum_range, ↓← mem_range, sum_range_succ, -neg_sub, ← two_mul, C]
  rw [(by grind : D.r = D.k - 1 + D.m)]; induction D.m
  · simp +contextual [rowParameter, ↓← Nat.lt_sub_iff_add_lt, ← mem_range, mul_sub, -neg_sub,
      C]; grind
  rename_i m ih
  -- The new row and its predecessor bound the negative progression.
  -- Negating both row parameters and shifting by one bounds the positive one.
  let w : ℤ := 2 * D.w (m + 1) τ
  let q := 2 * D.rowParameter τ (D.k - 1 + m)
  let r := 2 * D.rowParameter τ (D.k - 1 + (m + 1))
  have hr : r ≤ (D.t : ℤ) - w - 2 * D.t := by grind
  have hq : (D.t : ℤ) - w ≤ q := by grind
  have negStep : φ r ≤ g (D.t + 1) (D.t - w + 1) - g D.t (D.t - w) ∧
      g (D.t + 1) (D.t - w + 1) - g D.t (D.t - w) ≤ φ q :=
    clipIncrement x D.t (D.t - w) r q (by omega) hr hq
  have posStep : φ (-1 + -q) ≤ g (D.t : ℤ) (w + D.t) - g ((D.t : ℤ) - 1) (w + D.t - 1) ∧
      g (D.t : ℤ) (w + D.t) - g ((D.t : ℤ) - 1) (w + D.t - 1) ≤ φ (-1 + -r) := by
    have ht := D.r_add_six_le_t
    simpa only [sub_add_cancel] using
      clipIncrement x ((D.t : ℤ) - 1) (w + D.t - 1) (-1 + -q) (-1 + -r)
        (by omega) (by linarith only [hq]) (by linarith only [hr])
  clear hr hq
  -- The two inequalities suffice from here. Avoid splitting the four clips again.
  clear C
  clear_value g
  clear_value φ
  grind -ring -funext (splits := 40)

end Data

-- Adapted from rh-red/prime-root/RHRedPrimeRoot/Arrow.lean.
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


section
/-!
Experimental replacement for `IntegralPlace.exists_isLatticeLevel`.
The ordinary PrimeRoot endpoint does not import this module.

Adapted from New/Filling/StandardLevel.lean of the compact GRH proof by
Levent Alpöge with Claude, copyright 2026 Anthropic, PBC. Apache 2.0.
See the compact project's NOTICE and LICENSE.

Separate the exceptional two-dimensional plane from the orthonormal part
before multiplying the Gram matrices. Carry integrality through the three
factors of the floor basis without expanding the entries of their product.
-/

open Filter Fintype Level MatMul Matrix MeasureTheory NNReal Place Pointwise SemilocalField Sum
  Topology MeasureTheory.Measure

attribute [local simp] HyperbolicBasis.floorBasis Finset.mul_sum IsIntMatrix mul_mem
  IntegralPlace.data_mem flatChart IsStarStable.star_mem Size.HasMatSize Size.vecsOfSize
  ascConv funext_iff inclMatrix intVectors ite_mem mul_add mul_assoc sub_mem sum_mem

variable {ι : Type} {𝔰 : Shape} [Fintype ι] {m : ℕ}
variable {A : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A] {g : Aˣ}

set_option maxHeartbeats 0 in
/-- At a finite place, for self-conjugate N in R and a self-conjugate unit g of A lying in R,
and |κ| = |ι| + 2m + 1, the form in the lattice basis has a lattice level
`IntegralPlace.IsLatticeLevel` of modulus g. -/
lemma IntegralPlace.latticeLevelByBlocks {N} [IsHermUnit (latMiddleGram 𝔰 N).splitGram] (hN :
  N ∈ R ∧ star N = N) (hg : g.1 ∈ R ∧ star g.1 = g) (hm : 𝔰.k = card ι + 2 * m + 1) : ∃ F :
  Level ι (latMiddleGram 𝔰 N) m, P.IsLatticeLevel F ∧ F.g = g := by
  obtain ⟨⟨c, hc, e⟩, u, f⟩ := P.isAdelic.exists_norm_neg_one, isUnimodular_latMiddleGram 𝔰 hN,
    (equivOfCardEq (by simp +arith [hm]) : SplitIndex m ι ≃ {i // 𝔰.k₀ ≠ i})
  let E := inclMatrix A (![inl 𝔰.k₀, inr ()] ⊕ᵥ (inl <| f ·)) * @fromBlocks _ (SplitIndex m ι) _
    (SplitIndex m ι) A !![-1, -N * P.τ; 0, 1] 0 0 (fromBlocks 1 (fromCols 0 (P.τ • 1))
    (fromRows 0 (c • 1)) (fromBlocks 1 0 0 ((-star P.τ * c) • 1)))
  have hE : IsIntMatrix R E := .mul (by simp) (by simp [*])
  have restricted : (latMiddleGram 𝔰 N).submatrix
      (![inl 𝔰.k₀, inr ()] ⊕ᵥ (inl <| f ·)) (![inl 𝔰.k₀, inr ()] ⊕ᵥ (inl <| f ·)) =
      fromBlocks !![0, -1; -1, -N] 0 0 (1 : Matrix (SplitIndex m ι) (SplitIndex m ι) A) := by
    simp [entrywise, latMiddleGram, diagonal, (f _).2.symm, Subtype.val_inj] <;> grind
  let F : HyperbolicBasis ι (latMiddleGram 𝔰 N) m := ⟨E, by
    rw [gram_mul, gram_inclMatrix, restricted]
    simp [entrywise] <;> grind, by lia, by grind [md_det_eq_one, u.2]⟩
  have floorInt : IsIntMatrix R (F.floorBasis 𝔰.top) := by
    rw [HyperbolicBasis.floorBasis]
    exact .mul (.mul (by simp) (by simp [F, hE _, diagonal])) (by simp)
  let l := 𝔰.besselFrame 𝔰.top; let x : 𝔰.BesselIndex → A := Pi.single (𝔰.indexX₀ 𝔰.k₀) (-1)
  let J := (latMiddleGram 𝔰 N).splitGram; let φ p :=
    F.floorBasis 𝔰.top *ᵥ flatChart (hyperbolicGram _ 1) (P.skewUnitMul (J l l)) p
  obtain ⟨t, hx⟩ : (∀ p, φ p 𝔰.z = p.1.1) ∧ star x ᵥ* J = Pi.single l 1 ∧ x l = 0 :=
    by simp +zetaDelta [entrywise, splitGram, latMiddleGram, diagonal]
  have M := measurable_unitary_of_coe (f := fun p ↦
    U.of IsHermUnit.isUnit _ (exists_eichler_orbitPoint_eq (e := φ p) hx).1) (by fun_prop)
  have C := isClosed_of_entries_eq_one (J := J) (mem_floorGroup (l := 𝔰.n))
  have w := MeasurableEmbedding.subtype_coe C.measurableSet
  let ν : Measure besselH := .inv (haarMeasure ⟨⟨_, unitaryLevel_open_compact.2.inv.preimage_val
    C⟩, 1, by simp [unitaryLevel_open_compact.1.preimage_val.interior_eq]⟩)
  have n := (w.map_apply ν (unitaryLevel R 1 J)).trans ((inv_apply ..).trans haarMeasure_self)
  refine ⟨.mk F _ _ g _ _ _ (neZero_measureH := ⟨(by simp [·] at n)⟩) ⟨(ae_map_iff M.aemeasurable
    measurableSet_floorGroup).2 (.of_forall fun _ ↦ (exists_eichler_orbitPoint_eq hx).2.1 fun i
    k ↦ by simp [φ, ← mulVec_mulVec]; exact Finset.sum_eq_zero (by simp; grind [floorOf])),
    (Measure.map_map (by fun_prop) M).trans (.trans (Measure.map_congr
    ((quasiMeasurePreserving_fst.ae (quasiMeasurePreserving_fst.ae ae_isUnit)).mono fun p k ↦
    (exists_eichler_orbitPoint_eq hx).2.2 ?_ (by simpa [t])))
    (Measure.map_map (g := mulVec _) (by fun_prop) (by fun_prop)).symm)⟩ ⟨w.ae_map_iff.2 (by simp),
    fun s k ↦ (mconv_dirac ..).trans ((w.2.measurePreserving _).of_semiconj
    (measurePreserving_mul_right ν ⟨s, k⟩) (by tauto) (by fun_prop)).2, fun y ↦ by
    simp_rw [← n, w.map_apply]; exact measure_le_of_div_mem fun x ⟨v, b, c⟩ ↦ ⟨x, fun k ⟨w, e, f⟩ ↦
      mem_unitaryLevel_of_besselU_mul (mul_mem e ((besselS_le_normalizer_besselU
      (mem_unitriGroup_of_mem_floorGroup (k / x).2) _).1 (inv_mem b))) (k / x).2 (by
      simpa [div_eq_mul_inv] using div_mem f c)⟩⟩ hg.2 ⟨intVectors_open_compact_vol.1, by simp,
    intVectors_open_compact_vol.2.1.closure⟩ ⟨unitaryLevel_open_compact.2,
    unitaryLevel_open_compact.1.mul_left.measurableSet⟩, ⟨⟨u.splitGram, hE, hg⟩, ⟨.trans (by
    simp [intVectors_open_compact_vol, -intVectors]) ((measure_mono (s := (intUnits ×ˢ intVectors R
    _) ×ˢ {b | b.1 ∈ R}) ?_).trans (le_map_apply M.aemeasurable _)), by tauto⟩, x, hx⟩, rfl⟩
  · dsimp; erw [star_mulVec_dotProduct, mulVec_mulVec, mulVec_mulVec, F.gram_floorBasis,
      form_flatChart] <;> simp +zetaDelta [k]
  rintro ⟨⟨_, w⟩, b⟩ ⟨⟨⟨d, v, r, rfl⟩, y⟩, a⟩
  refine (fun c : ∀ i, φ ((v, w), b) i ∈ R ↦ u.splitGram.mem_unitaryLevel ?_ ?_) (floorInt.mulVec
    ?_) <;> simp (maxDischargeDepth := 19) [-sum_sum_type, entrywise, vecMulVec_apply, add_mem,
    vecMul, x, u.splitGram.isIntMatrix _, F, hE _, J, y _, a.out, *]
end

namespace QQRHGrid
open Lean
abbrev Renames := Std.HashMap Name Name
structure Entry where
  deps : Array Name
  deriving Inhabited
abbrev Graph := Std.HashMap Name Entry
structure Result where
  graph : Graph
  order : Array Name

namespace Bridge
/-- Only simple, nonrecursive project structures are candidates. -/
def supported (env : Environment) (d : InductiveVal) : Bool := Id.run do
  if d.isUnsafe || d.isRec || d.numNested != 0 || d.all != [d.name] ||
      d.ctors.length != 1 then return false
  let some i := env.getModuleIdxFor? d.name | return (`RHRedPrimeRoot).isPrefixOf d.name
  let some modInfo := env.header.modules[i.toNat]? | return false
  let m := modInfo.module
  return (`New).isPrefixOf m || (`Lib).isPrefixOf m || (`RHNative).isPrefixOf m ||
    (`RHRedPrimeRoot).isPrefixOf m

/-- Projections store their owner directly, outside the constant nodes. -/
partial def redirect (names : Renames) (e : Expr) : Expr :=
  e.replace fun t => match t with
    | .const n us => (names[n]?).map fun r => mkConst r us
    | .proj n i x => (names[n]?).map fun r => Expr.proj r i (redirect names x)
    | _ => none

def rebuild (env : Environment) (names : Renames) (d : InductiveVal)
    (fresh : Name) : CoreM Renames := do
  unless supported env d do throwError "Cannot rebuild inductive {d.name}"
  let [c] := d.ctors | throwError "Expected one constructor for {d.name}"
  let some (.ctorInfo ctor) := env.find? c | throwError "Missing constructor {c}"
  let moved := names.insert d.name fresh
  let newCtor := Name.str fresh "mk"
  let field : Constructor := { name := newCtor, type := redirect moved ctor.type }
  let ind : InductiveType := { name := fresh, type := redirect names d.type, ctors := [field] }
  addDecl (.inductDecl d.levelParams d.numParams [ind] false)
  return (moved.insert c newCtor).insert (mkRecName d.name) (mkRecName fresh)


end Bridge

-- Core's compiled fold deduplicates all constants. Collect projection
-- owners separately: the fold visits a projection's operand but ignores
-- its owner. The projection scan must also traverse nested projections.
private def references (e : Expr) : IO (Array Name) := do
  let constNames := e.getUsedConstants
  if (e.find? Expr.isProj).isNone then return constNames
  let owners ← IO.mkRef ({} : Std.HashSet Name)
  e.forEachWhere Expr.isProj fun t => do
    if let .proj n _ _ := t then owners.modify (·.insert n)
  let mut result := constNames
  for n in (← owners.get).toArray do
    if !constNames.contains n then result := result.push n
  return result

private def summarize (env : Environment) (ci : ConstantInfo) : IO Entry := do
  let mut deps ← references ci.type
  if let some v := ci.value? (allowOpaque := true) then
    deps := deps ++ (← references v)
  if let .inductInfo d := ci then
    if Bridge.supported env d then
      for c in d.ctors do
        let some (.ctorInfo ctor) := env.find? c | continue
        for n in (← references ctor.type) do
          if n != d.name && !deps.contains n then deps := deps.push n
  return ⟨deps⟩

/-- A declaration from an imported module can only refer to a grid
    lemma if its module defines or transitively imports that lemma.
    A missing or forward module edge keeps the entire affected branch.
    Local declarations, including the new grid lemmas, are always scanned. -/
private def gridCallers (env : Environment) (ids : Array Name) (seeds : NameHashSet) :
    Array Bool := Id.run do
  let mods := env.header.moduleData
  if mods.size != ids.size then return Array.replicate ids.size true
  let mut known : NameHashSet := {}
  let mut live := seeds
  let mut scanMask := #[]
  for i in [:mods.size] do
    let n := ids[i]!
    if (mods[i]!).imports.any (fun im => !known.contains im.module || live.contains im.module) then
      live := live.insert n
    known := known.insert n
    scanMask := scanMask.push (live.contains n)
  return scanMask

def scanClosure (env : Environment) (root : Name) (cache : Graph) (firstModule : Nat)
    (scanMask : Array Bool) : IO Result := do
  let mut graph := cache
  let mut reached : NameHashSet := {}
  let mut order := #[]
  let mut todo := #[(root, false)]
  while !todo.isEmpty do
    let (n, done) := todo.back!
    todo := todo.pop
    if done then
      order := order.push n
      continue
    if reached.contains n then continue
    reached := reached.insert n
    -- No earlier module can mention a declaration in the grid modules.
    if let some idx := env.getModuleIdxFor? n then
      if idx.toNat < firstModule then continue
      unless (scanMask[idx.toNat]?).getD true do continue
    let mut row := graph[n]?
    if row.isNone then
      let some ci := env.find? n | throw (IO.userError s!"Missing declaration {n}")
      let entry ← summarize env ci
      graph := graph.insert n entry
      row := some entry
    let entry := row.get!
    todo := todo.push (n, true)
    for d in entry.deps do
      if !reached.contains d then todo := todo.push (d, false)
  return ⟨graph, order⟩

private def proofAt (env : Environment) (n : Name) : CoreM TheoremVal := do
  let some (.thmInfo th) := env.find? n | throwError "Expected theorem {n}"
  return th

-- Adapted from rh-red/RHRed/Rewrite.lean and
-- rh-red/prime-root/PrimeRootPacking/Fusion.lean. Apply both sets of
-- reductions during redirection. Also update owners of nested projections.
namespace GridEq
open Lean

theorem chain.{u} {α : Sort u} {a b c d : α}
    (h : a = b) (i : b = c) (j : c = d) : a = d :=
  h.trans (i.trans j)

theorem mapBoth.{u,v,w} {α : Sort u} {β : Sort v} {γ : Sort w}
    (f : α → β → γ) {x y : α} {a b : β} (p : x = y) (q : a = b) :
    f x a = f y b :=
  congr (congrArg f p) q

theorem mapLeft.{u,v,w} {α : Sort u} {β : Sort v} {γ : Sort w}
    (f : α → β → γ) {x y : α} (a : β) (p : x = y) : f x a = f y a :=
  congrFun' (congrArg f p) a

private def compactTrans (e : Expr) (us : List Level) : Expr := Id.run do
  let a := e.getArg! 1 6
  let b := e.getArg! 2 6
  let c := e.getArg! 3 6
  let h := e.getArg! 4 6
  let k := e.appArg!
  if a == b || h.isAppOfArity ``Eq.refl 2 then return k
  if b == c || k.isAppOfArity ``Eq.refl 2 then return h
  let α := e.getArg! 0 6
  if a == c then return mkApp2 (mkConst ``Eq.refl us) α a
  if k.isAppOfArity ``Eq.trans 6 then
    return mkApp8 (mkConst ``chain us) α a b (k.getArg! 2 6) c h (k.getArg! 4 6) k.appArg!
  if h.isAppOfArity ``Eq.trans 6 then
    return mkApp8 (mkConst ``chain us) α a (h.getArg! 2 6) b c (h.getArg! 4 6) h.appArg! k
  return e

private def compactCongr (e : Expr) (us : List Level) (both : Bool) : Expr := Id.run do
  let n := if both then 8 else 6
  let h := e.appFn!.appArg!
  unless h.isAppOfArity ``congrArg 6 do return e
  let [u, _] := h.getAppFn.constLevels! | return e
  let f := h.getArg! 4 6
  let α := h.getArg! 0 6
  let β := e.getArg! 0 n
  let γ := e.getArg! 1 n
  let x := h.getArg! 2 6
  let y := h.getArg! 3 6
  if both then
    return mkApp10 (mkConst ``mapBoth (u :: us)) α β γ f x y
      (e.getArg! 4 n) (e.getArg! 5 n) h.appArg! e.appArg!
  return mkApp8 (mkConst ``mapLeft (u :: us)) α β γ f x y e.appArg! h.appArg!

private def simplify (e : Expr) : Expr := Id.run do
  let .app fn arg := e | return e
  let .const name us := e.getAppFn | return e
  if name == ``id && e.getAppNumArgs == 2 then return arg
  if name == ``Eq.trans && e.getAppNumArgs == 6 then return compactTrans e us
  if name == ``congr && e.getAppNumArgs == 8 then return compactCongr e us true
  if name == ``congrFun' && e.getAppNumArgs == 6 then return compactCongr e us false
  if name == ``Eq.symm && e.getAppNumArgs == 4 then
    if arg.isAppOfArity ``Eq.symm 4 then return arg.appArg!
    if arg.isAppOfArity ``Eq.refl 2 then return arg
  if (name == ``Eq.mp || name == ``Eq.mpr) && e.getAppNumArgs == 4 then
    let eq := fn.appArg!
    let a := e.getArg! 0 4
    let b := e.getArg! 1 4
    if a == b || eq.isAppOfArity ``Eq.refl 2 then return arg
    if eq.isAppOfArity ``propext 3 then
      let rule := if name == ``Eq.mp then ``Iff.mp else ``Iff.mpr
      return mkApp4 (mkConst rule) a b eq.appArg! arg
  if e.getAppNumArgs == 2 then
    if (name == ``of_eq_true && arg.isAppOfArity ``eq_true 2) ||
        (name == ``of_eq_false && arg.isAppOfArity ``eq_false 2) then
      return arg.appArg!
  return e


theorem transport.{u} {α : Sort u} {x y : α} (P : α → Prop) (h : x = y) (p : P x) : P y :=
  h ▸ p

theorem transportBack.{u} {α : Sort u} {x y : α} (P : α → Prop) (h : x = y) (p : P y) : P x :=
  h.symm ▸ p

theorem mapTrans.{u,v} {α : Sort u} {β : Sort v} {x y z : α} (f : α → β)
    (h : x = y) (k : y = z) : f x = f z :=
  congrArg f (h.trans k)

theorem mapSymm.{u,v} {α : Sort u} {β : Sort v} {x y : α} (f : α → β)
    (h : x = y) : f y = f x :=
  congrArg f h.symm

theorem twice.{u,v,w} {α : Sort u} {β : Sort v} {γ : Sort w} {x y : α}
    (f : α → β) (g : β → γ) (h : x = y) : g (f x) = g (f y) :=
  congrArg g (congrArg f h)

theorem mapThen.{u,v} {α : Sort u} {β : Sort v} {x y : α} (f : α → β) {z : β}
    (h : x = y) (k : f y = z) : f x = z :=
  (congrArg f h).trans k

theorem thenMap.{u,v} {α : Sort u} {β : Sort v} {x y : α} (f : α → β) {z : β}
    (h : z = f x) (k : x = y) : z = f y :=
  h.trans (congrArg f k)

theorem leftInv.{u} {α : Sort u} {x y z : α} (h : y = x) (k : y = z) : x = z :=
  h.symm.trans k

theorem rightInv.{u} {α : Sort u} {x y z : α} (h : x = y) (k : z = y) : x = z :=
  h.trans k.symm

/-- A simplifier proof ending with reflexivity already contains a proof
of the original equality. Recover it directly from the two congruences. -/
private def closingEq (h : Expr) : Option Expr := do
  if h.isAppOfArity ``mapLeft 8 then
    guard ((h.getArg! 3 8).isAppOfArity ``Eq 1)
    return h.appArg!
  if h.isAppOfArity ``mapBoth 10 then
    let eq := h.getArg! 3 10
    guard (eq.isAppOfArity ``Eq 1)
    return mkApp6 (mkConst ``rightInv eq.getAppFn.constLevels!) eq.appArg!
      (h.getArg! 4 10) (h.getArg! 5 10) (h.getArg! 6 10) (h.getArg! 8 10) h.appArg!
  if h.isAppOfArity ``congrArg 6 then
    let eq := h.getArg! 4 6
    guard (eq.isAppOfArity ``Eq 2)
    return mkApp4 (mkConst ``Eq.symm eq.getAppFn.constLevels!) (h.getArg! 0 6)
      (h.getArg! 2 6) (h.getArg! 3 6) h.appArg!
  none

/-- Eliminate repeated intermediate endpoints of transitivity and congruence.
No type inference or unfolding is needed to recognize these patterns. -/
def fuse (e : Expr) : Expr := Id.run do
  let .app fn k := e | return e
  let .const n us := e.getAppFn | return e
  if n == ``congrArg && e.getAppNumArgs == 6 then
    let f := fn.appArg!
    if k.isAppOfArity ``Eq.trans 6 then
      return mkApp8 (mkConst ``mapTrans us) (e.getArg! 0 6) (e.getArg! 1 6)
        (e.getArg! 2 6) (k.getArg! 2 6) (e.getArg! 3 6) f (k.getArg! 4 6) k.appArg!
    if k.isAppOfArity ``Eq.symm 4 then
      return mkApp6 (mkConst ``mapSymm us) (e.getArg! 0 6) (e.getArg! 1 6)
        (e.getArg! 3 6) (e.getArg! 2 6) f k.appArg!
    if k.isAppOfArity ``congrArg 6 then
      let [u, _] := k.getAppFn.constLevels! | return e
      return mkApp8 (mkConst ``twice (u :: us)) (k.getArg! 0 6) (e.getArg! 0 6)
        (e.getArg! 1 6) (k.getArg! 2 6) (k.getArg! 3 6) (k.getArg! 4 6) f k.appArg!
  if (n == ``Eq.mp || n == ``Eq.mpr) && e.getAppNumArgs == 4 then
    let h := fn.appArg!
    if h.isAppOfArity ``congrArg 6 then
      -- Eq.mp and Eq.mpr can move data as well as proofs. The transport
      -- lemmas here only cover congruences of Prop-valued predicates.
      unless h.getArg! 1 6 == mkSort .zero do return e
      let [u, _] := h.getAppFn.constLevels! | return e
      let rule := if n == ``Eq.mp then ``transport else ``transportBack
      return mkApp6 (mkConst rule [u]) (h.getArg! 0 6) (h.getArg! 2 6) (h.getArg! 3 6)
        (h.getArg! 4 6) h.appArg! k
  if n == ``of_eq_true && e.getAppNumArgs == 2 && k.isAppOfArity ``eq_true 2 then
    return k.appArg!
  if n == ``Eq.trans && e.getAppNumArgs == 6 then
    let h := fn.appArg!
    if k.isAppOfArity ``eq_self 2 then
      if let some p := closingEq h then
        return mkApp2 (mkConst ``eq_true) (e.getArg! 1 6) p
    if h.isAppOfArity ``congrArg 6 then
      return mkApp8 (mkConst ``mapThen h.getAppFn.constLevels!) (h.getArg! 0 6)
        (h.getArg! 1 6) (h.getArg! 2 6) (h.getArg! 3 6) (h.getArg! 4 6)
        (e.getArg! 3 6) h.appArg! k
    if k.isAppOfArity ``congrArg 6 then
      return mkApp8 (mkConst ``thenMap k.getAppFn.constLevels!) (k.getArg! 0 6)
        (k.getArg! 1 6) (k.getArg! 2 6) (k.getArg! 3 6) (k.getArg! 4 6)
        (e.getArg! 1 6) h k.appArg!
    if h.isAppOfArity ``Eq.symm 4 then
      return mkApp6 (mkConst ``leftInv us) (e.getArg! 0 6) (e.getArg! 1 6)
        (e.getArg! 2 6) (e.getArg! 3 6) h.appArg! k
    if k.isAppOfArity ``Eq.symm 4 then
      return mkApp6 (mkConst ``rightInv us) (e.getArg! 0 6) (e.getArg! 1 6)
        (e.getArg! 2 6) (e.getArg! 3 6) h k.appArg!
  return e


private partial def visit (names : Renames) (e : Expr) :
    StateM (Std.HashMap Expr Expr) Expr := do
  match e with
  | .const n us => return .const ((names[n]?).getD n) us
  | .bvar .. | .sort .. | .lit .. | .fvar .. | .mvar .. => return e
  | _ =>
    if let some r := (← get)[e]? then return r
    let node ← e.traverseChildren (visit names)
    let r := match node with
      | .proj n i x => Expr.proj ((names[n]?).getD n) i x
      | .mdata _ x => x
      | .app .. => fuse (simplify node)
      | _ => node
    modify fun cache => cache.insert e r
    return r

def redirectProof (names : Renames) (src fresh : Name) (body : Expr) : CoreM Expr := do
  unless src == ``Data.exists_isTriangle ||
      (#[27, 68, 84, 90, 139, 151, 171, 178] : Array Nat).contains names.size do
    return Bridge.redirect names body
  let start ← IO.monoMsNow
  let folded := (visit names body).run' {}
  let elapsed := (← IO.monoMsNow) - start
  logInfo m!"QQRH_EQ stage={fresh} src={src} elapsed_ms={elapsed}"
  return folded

/-- Fold the concrete block proof once, before the graph is built. -/
def lattice : CoreM Name := do
  let th ← proofAt (← getEnv) ``IntegralPlace.latticeLevelByBlocks
  let fresh := `QQRHGrid.latticeFolded
  let start ← IO.monoMsNow
  let value := (visit {} th.value).run' {}
  if value == th.value then return th.name
  if value.getUsedConstants.contains th.name then throwError "Lattice proof retained its source"
  addDecl (.thmDecl { th with name := fresh, value, all := [fresh] })
  let elapsed := (← IO.monoMsNow) - start
  logInfo m!"QQRH_EQ stage={fresh} src={th.name} elapsed_ms={elapsed}"
  return fresh

end GridEq

/-- Check each exchange at its original type. For scheduling, give the old
lemma a single edge to its new proof. This visits replacements themselves
in dependency order. The steepness proof already uses the new gap directly.
The resulting declarations still have ordinary kernel-checked bodies. -/
def stage (env : Environment) (root : Name)
    (changes : Array (Name × Name)) : CoreM (Name × Renames) := do
  let mut swaps : Renames := {}
  let mut graph : Graph := {}
  let ids := env.header.moduleNames
  let mut cutoff := ids.size
  let mut seeds : NameHashSet := {}
  for (src, dest) in changes do
    let some idx := env.getModuleIdxFor? src | throwError "Unimported input {src}"
    cutoff := min cutoff idx.toNat
    seeds := seeds.insert ids[idx.toNat]!
    let th ← proofAt env src
    let fresh := Name.num `QQRHGrid.InputCheck swaps.size
    if src == ``IntegralPlace.exists_isLatticeLevel then
      let repl ← proofAt env dest
      if repl.value.getUsedConstants.contains src then
        throwError "Lattice replacement depends on its original theorem"
    let value := mkConst dest (th.levelParams.map Level.param)
    addDecl (.thmDecl { th with name := fresh, value, all := [fresh] })
    swaps := swaps.insert src dest
    graph := graph.insert src ⟨#[dest]⟩
  let start ← IO.monoMsNow
  let scanMask := gridCallers env ids seeds
  let filtered ← IO.monoMsNow
  let work ← scanClosure env root graph cutoff scanMask
  let scanned ← IO.monoMsNow
  let mut names : Renames := {}
  let mut structures : Nat := 0
  for n in work.order do
    if let some dest := swaps[n]? then
      names := names.insert n ((names[dest]?).getD dest)
      continue
    if names.contains n || !work.graph[n]!.deps.any (fun d => names.contains d) then continue
    let fresh := if n == root then `QQRHGrid.eventualRaw
      else if n == ``RHRed.Box.cap then `QQRHGrid.cap
      else Name.num `QQRHGrid.Stage names.size
    match env.find? n with
    | some (.thmInfo th) =>
      let type := Bridge.redirect names th.type
      let value ← GridEq.redirectProof names n fresh th.value
      if type == th.type && value == th.value then continue
      addDecl (.thmDecl { th with name := fresh, type, value, all := [fresh] })
    | some (.defnInfo d) =>
      let type := Bridge.redirect names d.type
      let value := Bridge.redirect names d.value
      if type == d.type && value == d.value then continue
      addDecl (.defnDecl { d with name := fresh, type, value, all := [fresh] })
    | some (.inductInfo d) =>
      names ← Bridge.rebuild env names d fresh
      structures := structures + 1
      continue
    | _ => throwError "Unsupported caller of a grid replacement: {n}"
    if names.size == 27 then logInfo m!"QQRH_STAGE_NAME {fresh} source={n}"
    names := names.insert n fresh
  let some staged := names[root]? | throwError "No change reached {root}"
  for (src, _) in changes do
    unless names.contains src do throwError "Missed proof replacement {src}"
  unless names.contains ``RHRed.Box.cap do throwError "Cap did not use new grid proofs"
  let rebuilt ← IO.monoMsNow
  logInfo m!"QQRH_TIMES scan_ms={scanned - start} check_ms={rebuilt - scanned}"
  logInfo m!"QQRH_MODULES filter_ms={filtered - start} kept={(scanMask.filter id).size} total={scanMask.size}"
  logInfo m!"QQRH_GRID redirected={names.size} structures={structures} examined={work.order.size}"
  return (staged, names)


end QQRHGrid

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-!
Check only the six residue and multiplier pairs compatible with both
ends of a small edge modulo 24. The 960 admissible residues have
coordinates of sizes 4, 4, 6 and 10. Only the checked local inequalities
are needed from the table, so the proof is independent of the packing scheme.
-/
namespace QQRHPrimeRootArithmetic.PackedJump
open PrimeSeedAdmissibility

private def good (a : ℕ) : Prop :=
  (a % 8 = 1 ∨ a % 8 = 7) ∧ a % 3 ≠ 0

private instance decGood (a : ℕ) : Decidable (good a) := by
  unfold good
  infer_instance

-- The offset theorem handles 8 and 3 once, for both ends of a step.
private def coprimeRow (a : ℕ) : Prop :=
  a % 5 ≠ 0 ∧ a % 7 ≠ 0 ∧ a % 11 ≠ 0

private instance decCoprimeRow (a : ℕ) : Decidable (coprimeRow a) := by
  unfold coprimeRow
  infer_instance

private def admissibleRow (a : ℕ) : Prop := good a ∧ coprimeRow a

-- Count survival in the first 28 rounds, with five bits per row.
private def table : ℕ :=
  0xe1066100a70a3959da42be23ae5a97942b98e8a4294a5014a1e52b8942d98e766ac4d32eae6084210802108535405a0616246dae1981ee8e800000000000018c611806318cca9052033ac6000000000000042108420084142e843c00360ca54b6350150c63aadb401991b6eace3606aef1084210042089d8a4241b882f2108420c83190254b6350110c525cd91ac63182e6ca360e94a000000000000042108420084142e843c003604a4294a5014a1626ad4c01988764ac4b306ae10802108421086607a96638877200832108420a807a2085e188a0243b135980c0000000000000802108421086627a9663887742e843c08460e857b6355e18ca3aadb435991b6eace3606aef0802108421086617a9663887720c832108420e857b6355e18ca1a46b1b598142e6ca360694a10f029c6b9780e7b9e6e7a96010c6118c63181250da4e51840000000000000084290a5294a010f029c6b9780e7b9e6e7a96010c6118c63181250da4e51840000000000000084290a5294a010f029c6b9780e7b9e6e7a96010c6118c63181250da4e51840000000000000084290a5294a010f029c6b9780e7b9e6e7a96010c6118c63181250da4e51840000000000000084290a5294a00000000000000000000000000000000000000000000000000000000000000000000000000000802108421086607a96638877200832108420a807a2085e188a0243b135980c0000000000000802108421086607a96638877200832108420a807a2085e188a0243b135980c0000000000000802108421086607a96638877200832108420a807a2085e188a0243b135980c000000000000

private def label (a : ℕ) : ℕ :=
  let i := 240 * (a / 6 % 4) + 60 * (a % 5) + 10 * (a % 7) + a % 11 - 71
  Nat.shiftRight table (5 * i) % 32

private def localTest (a k : ℕ) : Prop :=
  let b := (2 * k * a + 1) % 9240
  coprimeRow b →
    (if label a < 28 then decide (label b < label a)
     else decide (label b < 12 ∨ (k = 1 ∧ 28 ≤ label b))) = true

private instance decLocal (a k : ℕ) : Decidable (localTest a k) := by
  unfold localTest
  infer_instance

private def blockTest (q : ℕ) : Prop :=
  (coprimeRow (24*q + 1) → localTest (24*q + 1) 3) ∧
  (coprimeRow (24*q + 7) → localTest (24*q + 7) 5) ∧
  (coprimeRow (24*q + 17) → localTest (24*q + 17) 3 ∧ localTest (24*q + 17) 4) ∧
  (coprimeRow (24*q + 23) → localTest (24*q + 23) 1 ∧ localTest (24*q + 23) 4)

private instance decBlock (q : ℕ) : Decidable (blockTest q) := by
  unfold blockTest
  infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked : ∀ q : Fin 385, blockTest q.val := by
  decide +kernel

private theorem offsets : ∀ r : Fin 24, ∀ k : Fin 7, 1 ≤ k.val →
    good r.val → good ((2 * k.val * r.val + 1) % 24) →
    (r.val = 1 ∧ k.val = 3) ∨ (r.val = 7 ∧ k.val = 5) ∨
    (r.val = 17 ∧ k.val = 3) ∨ (r.val = 17 ∧ k.val = 4) ∨
    (r.val = 23 ∧ k.val = 1) ∨ (r.val = 23 ∧ k.val = 4) := by
  decide +kernel

private theorem good_of_row {a : ℕ} (h : admissibleRow a) : good (a % 24) := by
  unfold good
  rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 24),
    Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 24)]
  exact h.1

private theorem step_mod (a k d : ℕ) :
    (2*k*a+1) % d = (2*k*(a % d)+1) % d := by
  rw [Nat.add_mod (2*k*a) 1, Nat.add_mod (2*k*(a % d)) 1,
    Nat.mul_mod (2*k) a, Nat.mul_mod (2*k) (a % d), Nat.mod_mod]

private theorem edgeTest {a k : ℕ} (ha : a < 9240) (hrow : admissibleRow a)
    (hk : 1 ≤ k) (hk' : k ≤ 6) (hnext : admissibleRow ((2*k*a+1) % 9240)) :
    localTest a k := by
  have hs := good_of_row hnext
  rw [Nat.mod_mod_of_dvd _ (by decide : 24 ∣ 9240), step_mod a k 24] at hs
  have hc := offsets ⟨a % 24, Nat.mod_lt _ (by decide)⟩ ⟨k, Nat.lt_succ_of_le hk'⟩ hk
    (good_of_row hrow) hs
  change (a%24 = 1 ∧ k = 3) ∨ (a%24 = 7 ∧ k = 5) ∨
    (a%24 = 17 ∧ k = 3) ∨ (a%24 = 17 ∧ k = 4) ∨
    (a%24 = 23 ∧ k = 1) ∨ (a%24 = 23 ∧ k = 4) at hc
  have hb : blockTest (a / 24) := checked ⟨a / 24, (Nat.div_lt_iff_lt_mul (by decide : 0 < 24)).mpr ha⟩
  have ht : coprimeRow a → localTest a k := by
    rw [← Nat.div_add_mod a 24]
    rcases hc with ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩
    all_goals rw [h]
    · exact hb.1
    · exact hb.2.1
    · exact fun hr => (hb.2.2.1 hr).1
    · exact fun hr => (hb.2.2.1 hr).2
    · exact fun hr => (hb.2.2.2 hr).1
    · exact fun hr => (hb.2.2.2 hr).2
  exact ht hrow.2

private def node (i : ℕ) := primeChain 5 i

private theorem nodePrime (i : ℕ) : Nat.Prime (node i) ∧ 3 ≤ node i :=
  primeChain_invariant (p := 5) (by decide) (by decide) i

private theorem nodeEdge (i : ℕ) : Admissible (node i) (node (i+1)) :=
  primeChain_admissible (p := 5) (by decide) (by decide) i

private theorem increasing : StrictMono node :=
  strictMono_nat_of_lt_succ fun i => primeChain_step_gt (p := 5) (by decide) (by decide) i

theorem chainLower (n : ℕ) : n ≤ primeChain 5 n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (increasing (Nat.lt_succ_self n)))

private theorem avoid {p d : ℕ} (hp : Nat.Prime p) (h1 : 1 < d) (hd : d < p) :
    p % d ≠ 0 := by
  intro h
  exact ((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)).elim h1.ne' hd.ne

private theorem nodeRow (i : ℕ) (hi : 2 ≤ i) : admissibleRow (node i % 9240) := by
  obtain ⟨j,rfl⟩ : ∃ j, i = j + 1 :=
    ⟨i - 1, (Nat.sub_add_cancel ((by decide : 1 ≤ 2).trans hi)).symm⟩
  have hle : 11 ≤ node 1 := (nodeEdge 0).lower_bound
  have hgt : 11 < node (j+1) := hle.trans_lt (increasing (show 1 < j+1 from hi))
  have hp := (nodePrime (j+1)).1
  have h8 : node (j+1) % 8 = 1 ∨ node (j+1) % 8 = 7 := by
    let : Fact (Nat.Prime (node (j+1))) := ⟨hp⟩
    have hne : node (j+1) ≠ 2 := ((by decide : 2 ≤ 11).trans_lt hgt).ne'
    exact (ZMod.exists_sq_eq_two_iff (p := node (j+1)) hne).mp
      (prime_factor_two_isSquare (nodePrime j).1 (nodePrime j).2 hp (nodeEdge j).divides)
  unfold admissibleRow good coprimeRow
  rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 9240),
      Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9240),
      Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 9240),
      Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 9240),
      Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 9240)]
  exact ⟨⟨h8, avoid hp (by decide) ((by decide : 3 ≤ 11).trans_lt hgt)⟩,
    avoid hp (by decide) ((by decide : 5 ≤ 11).trans_lt hgt),
    avoid hp (by decide) ((by decide : 7 ≤ 11).trans_lt hgt), avoid hp (by decide) hgt⟩

private def height (i : ℕ) := label (node i % 9240)

private theorem smallEdge {i : ℕ} (hi : 2 ≤ i)
    (hs : node (i+1) < 14 * node i + 1) :
    (height (i+1) < height i ∨ 28 ≤ height i) ∧
    (28 ≤ height i → 12 ≤ height (i+1) →
      node (i+1) = 2 * node i + 1 ∧ 28 ≤ height (i+1)) := by
  obtain ⟨k, hk⟩ := (nodeEdge i).progression
  have hp := (nodePrime (i+1)).1
  have hq : node (i+1) = 2 * k * node i + 1 := by
    rw [Nat.mul_right_comm 2 k (node i), ← hk, Nat.sub_add_cancel hp.one_lt.le]
  have hk1 : 1 ≤ k := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, mul_zero, zero_mul, zero_add] at hq
    exact hp.ne_one hq
  have hk6 : k ≤ 6 := by
    by_contra h
    have hm : 14 ≤ 2*k := Nat.mul_le_mul_left 2 (show 7 ≤ k from lt_of_not_ge h)
    rw [hq] at hs
    exact (not_le_of_gt hs) (Nat.succ_le_succ (Nat.mul_le_mul_right (node i) hm))
  have hres : node (i+1) % 9240 = (2*k*(node i % 9240)+1) % 9240 := by
    rw [hq, step_mod (node i) k 9240]
  have hnext := nodeRow (i+1) (hi.trans (Nat.le_succ i))
  have hn := hnext
  rw [hres] at hn
  have hcheck := edgeTest (Nat.mod_lt _ (by decide : 0 < 9240)) (nodeRow i hi) hk1 hk6 hn
  dsimp only [localTest] at hcheck
  rw [← hres] at hcheck
  have ht := hcheck hnext.2
  change (if height i < 28 then decide (height (i+1) < height i)
    else decide (height (i+1) < 12 ∨ (k = 1 ∧ 28 ≤ height (i+1)))) = true at ht
  split at ht <;> simp only [decide_eq_true_eq] at ht
  · rename_i hlt
    exact ⟨Or.inl ht, fun h => False.elim ((not_le_of_gt hlt) h)⟩
  · rename_i hge
    refine ⟨Or.inr (le_of_not_gt hge), fun _ h => ?_⟩
    obtain ⟨he,hb⟩ := ht.resolve_left (not_lt_of_ge h)
    exact ⟨by rw [hq, he, mul_one], hb⟩

private theorem survives (d : ℕ) (hd : d ≤ 28) {i : ℕ} (hi : 2 ≤ i)
    (hs : ∀ j : ℕ, i ≤ j → j < i + d → node (j+1) < 14 * node j + 1) :
    d ≤ height i := by
  induction d generalizing i with
  | zero => simp
  | succ d ih =>
    have hnext := ih (i := i+1) ((Nat.le_succ d).trans hd) (hi.trans (Nat.le_succ i))
      (fun j hj hj' => hs j ((Nat.le_succ i).trans hj)
        (lt_of_lt_of_eq hj' (Nat.succ_add i d)))
    have hr := (smallEdge hi (hs i le_rfl (Nat.lt_succ_of_le (Nat.le_add_right i d)))).1
    exact hr.elim (fun h => hnext.trans_lt h) (fun h => hd.trans h)

-- After 28 small steps the starting residue is in the stable set.
-- An exit leaves at most 11 further small steps.
private theorem forced (i L : ℕ) (hi : 2 ≤ i) (hstart : 28 ≤ height i)
    (hs : ∀ j : ℕ, i ≤ j → j < i + L + 12 → node (j+1) < 14 * node j + 1) :
    node (i + L) + 1 = 2 ^ L * (node i + 1) ∧ 28 ≤ height (i+L) := by
  induction L with
  | zero => simpa using hstart
  | succ L ih =>
    have hL := Nat.le_add_right i L
    have hL' := hL.trans (Nat.le_succ _)
    obtain ⟨hprev,hprevH⟩ := ih (fun j hj hj' =>
      hs j hj (hj'.trans_le (Nat.add_le_add (Nat.le_succ (i+L)) (le_refl 12))))
    have htail := survives 12 (by decide) (i := i+L+1) (hi.trans hL')
      (fun j hj hj' => hs j (hL'.trans hj) hj')
    obtain ⟨hstep,hb⟩ := (smallEdge (i := i+L) (hi.trans hL)
      (hs (i+L) hL ((Nat.lt_succ_self (i+L)).trans_le (Nat.le_add_right _ 12)))).2 hprevH htail
    refine ⟨?_, hb⟩
    rw [show i + L.succ = i + L + 1 from rfl, hstep, pow_succ]
    calc
      _ = 2 * (node (i+L) + 1) := by rw [Nat.mul_add, mul_one]
      _ = _ := by rw [hprev, Nat.mul_left_comm 2 (2 ^ L), Nat.mul_assoc (2 ^ L) 2]

private theorem obstruct (t : ℕ)
    (h : node (t+2 + (node t - 1)) + 1 =
       2 ^ (node t - 1) * (node (t+2) + 1)) : False := by
  let a := node t
  let r := node (t+1)
  let p := node (t+2)
  let b := node (t+2 + (a-1))
  have ha : 1 ≤ a := le_trans (by decide : 1 ≤ 3) (nodePrime t).2
  have hr : 1 < r := (nodePrime (t+1)).1.one_lt
  have hp : 1 ≤ p := (nodePrime (t+2)).1.one_lt.le
  have hb : r < b := increasing ((Nat.lt_succ_self (t+1)).trans_le (Nat.le_add_right _ (a-1)))
  have hdiv : r ∣ p - 1 :=
    dvd_trans (Nat.dvd_mul_left r 2) (nodeEdge (t+1)).progression
  obtain ⟨x,hx⟩ := hdiv
  obtain ⟨y,hy⟩ := (show r ∣ mersenne a from (nodeEdge t).divides)
  have h2 : 2 ^ (a-1) * 2 = r * y + 1 := by
    rw [← pow_succ, Nat.sub_add_cancel ha, ← hy]
    exact (succ_mersenne a).symm
  have hbad : r ∣ b := by
    refine ⟨2 ^ (a-1) * x + y, ?_⟩
    suffices he : b+1 = r*(2 ^ (a-1)*x+y)+1 from Nat.add_right_cancel he
    calc
      b+1 = 2 ^ (a-1) * (p+1) := h
      _ = 2 ^ (a-1) * (r*x+2) := by
        rw [← hx, show p-1+2 = p+1 from congrArg Nat.succ (Nat.sub_add_cancel hp)]
      _ = 2 ^ (a-1) * (r*x) + (r*y+1) := by rw [Nat.mul_add, h2]
      _ = _ := by
        rw [Nat.mul_add r (2 ^ (a-1) * x) y, Nat.mul_left_comm r (2 ^ (a-1)) x, Nat.add_assoc]
  have hprime : Nat.Prime b := (nodePrime _).1
  exact ((Nat.dvd_prime hprime).mp hbad).elim hr.ne' hb.ne

/-- A small-edge path of length 28 must start in the stable set.
    The preceding prime obstructs a run of p_(n-2) - 1 doubling steps. -/
theorem jump14Window (n : ℕ) (hn : 2 ≤ n) :
    ∃ i : ℕ, n ≤ i ∧ i < n + max 28 (primeChain 5 (n - 2) + 11) ∧
      14 * primeChain 5 i + 1 ≤ primeChain 5 (i + 1) := by
  obtain ⟨t,rfl⟩ : ∃ t, n = t+2 := ⟨n-2, (Nat.sub_add_cancel hn).symm⟩
  change ∃ i : ℕ, t+2 ≤ i ∧ i < t+2 + max 28 (node t + 11) ∧
    14 * node i + 1 ≤ node (i+1)
  by_contra hb
  have hs : ∀ j : ℕ, t+2 ≤ j → j < t+2 + max 28 (node t + 11) →
      node (j+1) < 14 * node j + 1 :=
    fun j hj hj' => lt_of_not_ge (fun h => hb ⟨j,hj,hj',h⟩)
  have hstart := survives 28 le_rfl hn
    (fun j hj hj' => hs j hj (hj'.trans_le (Nat.add_le_add (le_refl _) (le_max_left _ _))))
  have ha : 1 ≤ node t := (nodePrime t).1.one_lt.le
  have hlen : node t - 1 + 12 ≤ max 28 (node t + 11) :=
    (show node t - 1 + 12 = node t + 11 from
      congrArg (fun q : ℕ => q + 11) (Nat.sub_add_cancel ha)).le.trans (le_max_right _ _)
  have hw : t+2 + (node t-1) + 12 ≤ t+2 + max 28 (node t + 11) :=
    (Nat.add_assoc _ _ _).le.trans (Nat.add_le_add (le_refl (t+2)) hlen)
  exact obstruct t (forced (t+2) (node t-1) hn hstart
    (fun j hj hj' => hs j hj (hj'.trans_le hw))).1

theorem jump14Tight (n : ℕ) (hn : 2 ≤ n) :
    ∃ i : ℕ, n ≤ i ∧ i < n + primeChain 5 (n - 2) + 26 ∧
      14 * primeChain 5 i + 1 ≤ primeChain 5 (i + 1) := by
  obtain ⟨i,hi,hu,h⟩ := jump14Window n hn
  have ha : 3 ≤ primeChain 5 (n - 2) := (nodePrime _).2
  have hw : max 28 (primeChain 5 (n - 2) + 11) ≤ primeChain 5 (n - 2) + 26 :=
    max_le ((by decide : 28 ≤ 3+26).trans (Nat.add_le_add ha (le_refl 26)))
      (Nat.add_le_add (le_refl _) (by decide : 11 ≤ 26))
  exact ⟨i,hi,hu.trans_le ((Nat.add_le_add (le_refl n) hw).trans
    (Nat.add_assoc n (primeChain 5 (n - 2)) 26).symm.le),h⟩

theorem jump14 : PrimeRootJump14 := by
  intro n hn
  obtain ⟨i,hi,hu,h⟩ := jump14Tight n hn
  exact ⟨i,hi,Nat.lt_succ_of_lt hu,h⟩

theorem jump14Infinite : PrimeRootJump14Infinite := by
  intro N
  obtain ⟨i,hi,_,h⟩ := jump14Window (max N 2) (le_max_right _ _)
  exact ⟨i, (le_max_left _ _).trans hi, h⟩

end QQRHPrimeRootArithmetic.PackedJump

/- A single unshifted Gaussian controls all three upper-window errors.
   Half the spare quadratic exponent absorbs the derivative factor,
   the other half absorbs the exponential tilt. -/
namespace QQRHPrimeRootArithmetic.PartB.Compact
open MeasureTheory
noncomputable section

private def highIntegrand (m h : ℕ) (b : Bool) (A S a x : ℝ) : ℝ :=
  |deriv (gaussWeight m h b) x| * sourceMajorant A S (Real.exp a) x

private def highLogIntegrand (m h : ℕ) (b : Bool) (A S a v : ℝ) : ℝ :=
  |scoreSlope m h b v| *
    (A * ((v+a)^2 * Real.exp (v/2-a) + (v+S) * Real.exp (-(v/2))) + 2)

private theorem high_change_point (m h : ℕ) (b : Bool) (A S a v : ℝ) :
    (highIntegrand m h b A S a ∘ Real.exp) v * Real.exp v =
      highLogIntegrand m h b A S a v := by
  have hd := congrArg (fun z : ℝ => |z|) (gaussWeight_deriv_exp m h b v)
  simp only [abs_mul, abs_of_pos (Real.exp_pos _)] at hd
  have hx : Real.exp (-(v/2)) * Real.exp v / Real.exp a = Real.exp (v/2-a) := by
    rw [← Real.exp_add, ← Real.exp_sub]
    congr 1
    ring
  have hs : Real.exp (-(v/2)) * Real.sqrt (Real.exp v) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_add,
      show -(v/2) + v * (1/2) = 0 by ring, Real.exp_zero]
  calc
    _ = |scoreSlope m h b v| *
        (Real.exp (-(v/2)) * sourceMajorant A S (Real.exp a) (Real.exp v)) := by
      simp only [Function.comp_apply, highIntegrand]
      rw [mul_right_comm, mul_comm |deriv (gaussWeight m h b) (Real.exp v)|, hd]
      ring
    _ = _ := by
      unfold highLogIntegrand sourceMajorant
      rw [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',
        Real.log_exp, Real.log_exp, ← hx]
      linear_combination 2 * |scoreSlope m h b v| * hs

private theorem high_change (m h : ℕ) (b : Bool) (A S a c : ℝ) :
    (∫ x in Real.exp a..Real.exp c, highIntegrand m h b A S a x) =
      ∫ v in a..c, highLogIntegrand m h b A S a v := by
  have hc : ContinuousOn (highIntegrand m h b A S a) (Real.exp '' Set.uIcc a c) := by
    have hc' : ContinuousOn (sourceMajorant A S (Real.exp a)) (Set.Ioi 0) := by
      intro x hx
      have hx' : 0 < x := hx
      apply ContinuousAt.continuousWithinAt
      unfold sourceMajorant
      fun_prop (disch := positivity)
    refine ((gaussWeight_deriv_continuous m h b).abs.mul hc').mono ?_
    rintro _ ⟨v, _, rfl⟩
    exact Real.exp_pos v
  have he := intervalIntegral.integral_comp_mul_deriv'
    (fun x _ => Real.hasDerivAt_exp x) Real.continuous_exp.continuousOn hc
  rw [← he]
  simp_rw [high_change_point]

private theorem high_wide_integral {t a c : ℝ} (ht : 0 < t) (hac : a ≤ c) (y : ℝ) :
    (∫ v in a..c, wide t y v) ≤ 3 / 2 := by
  have hn : ∀ v, 0 ≤ wide t y v := by intro v; unfold wide; positivity
  obtain ⟨hw, hw'⟩ := wide_integral ht y
  rw [intervalIntegral.integral_of_le hac]
  calc
    _ ≤ ∫ v, wide t y v := setIntegral_le_integral hw (Filter.Eventually.of_forall hn)
    _ = Real.sqrt 2 := hw'
    _ ≤ _ := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem slope_pair {m h : ℕ} {b : Bool} {N a c : ℝ}
    (p : BudgetParams m h b N a c) (v : ℝ) :
    |scoreSlope m h b v| ≤ (5 / 8) * wide (heatTime h) (center m h b) v ∧
    |scoreSlope m h b v| * Real.exp (v/2-a) ≤
      5 / 8 * (Real.exp (-(3*N/20)) * wide (heatTime h) (center m h b) v) := by
  let d := scoreDrift m h b v
  let k := heatTime h * d ^ 2 / 4
  have ht := p.tpos
  have hH : 0 ≤ scoreBell m h b v := by unfold scoreBell; positivity
  have hw : Real.exp (k+k) * scoreBell m h b v = wide (heatTime h) (center m h b) v := by
    have hex : k+k + -((v - center m h b) ^ 2) / (4 * heatTime h) =
        -(1 / (8 * heatTime h)) * (v - center m h b) ^ 2 := by
      unfold k d scoreDrift
      field_simp
      ring
    unfold scoreBell wide
    rw [← mul_div_assoc, ← Real.exp_add, hex]
  have hk : 16 * d ^ 2 ≤ k := by
    unfold k
    linarith only [mul_le_mul_of_nonneg_right p.tlo (sq_nonneg d)]
  have hs : |scoreSlope m h b v| ≤ 5 / 8 * (Real.exp k * scoreBell m h b v) := by
    have hcoef : |1 / 2 + d| ≤ 5 / 8 * Real.exp k := by
      apply abs_le.mpr
      constructor
      · linarith only [hk, Real.add_one_le_exp k, sq_nonneg (4*d+1), sq_nonneg d]
      · linarith only [hk, Real.add_one_le_exp k, sq_nonneg (4*d-1), sq_nonneg d]
    unfold scoreSlope
    rw [abs_mul, abs_neg, abs_of_nonneg hH, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcoef hH
  rw [← hw]
  constructor
  · have hk0 : 0 ≤ k := (by positivity : 0 ≤ 16*d^2).trans hk
    exact hs.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (le_add_of_nonneg_right hk0)) hH) (by norm_num))
  · have hd : 2 * heatTime h * d = v - center m h b := by
      rw [mul_comm]
      exact div_mul_cancel₀ _ (by positivity : 2 * heatTime h ≠ 0)
    have he : k + (v/2-a) ≤ -(3*N/20) + (k+k) := by
      unfold k
      linarith only [hd, mul_nonneg ht.le (sq_nonneg (d-2)), p.large, p.yhi, p.left, p.thi]
    refine (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le).trans ?_
    rw [mul_assoc (5/8 : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 5/8)
    rw [mul_right_comm, ← Real.exp_add, ← mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) hH

private theorem high_point {m h : ℕ} {b : Bool} {N a c A S v : ℝ}
    (p : BudgetParams m h b N a c) (hA : 0 < A) (hv : v ∈ Set.Icc a c) :
    highLogIntegrand m h b A S a v ≤
      (5/8 * (A * (16 * N^2 + (3*N + |S|)) * Real.exp (-(3*N/20)) + 2)) *
        wide (heatTime h) (center m h b) v := by
  have hN := p.npos
  obtain ⟨hs,he₁⟩ := slope_pair p v
  have he₂ : |scoreSlope m h b v| * Real.exp (-(v/2)) ≤
      5 / 8 * (Real.exp (-(3*N/20)) * wide (heatTime h) (center m h b) v) := by
    have hex : Real.exp (-(v/2)) ≤ Real.exp (-(3*N/20)) :=
      Real.exp_le_exp.mpr (by linarith only [hv.1, p.left, p.large])
    calc
      _ ≤ (5 / 8 * wide (heatTime h) (center m h b) v) * Real.exp (-(3*N/20)) :=
        mul_le_mul hs hex (Real.exp_pos _).le (by unfold wide; positivity)
      _ = _ := by rw [mul_right_comm, mul_assoc]
  have hsq : (v+a)^2 ≤ 16 * N^2 := by
    have hu : v+a ≤ 4*N := by linarith only [p.left, hv.2, p.chi, hN]
    have hl : 0 ≤ v+a := by linarith only [p.apos, hv.1]
    exact (pow_le_pow_left₀ hl hu 2).trans (le_of_eq (by ring))
  have hl : v+S ≤ 3*N + |S| := add_le_add (hv.2.trans p.chi) (le_abs_self S)
  have h₁ := mul_le_mul hsq he₁ (by positivity) (by positivity)
  have h₂ := mul_le_mul hl he₂ (by positivity) (by positivity)
  have htot := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hA.le
  unfold highLogIntegrand
  linarith only [htot, hs]

-- The additional N/40 pays for the entire polynomial on the upper interval.
private theorem absorb {N S : ℝ} (hN : 1024 ≤ N) :
    (16 * N^2 + (3*N + |S|)) * Real.exp (-(3*N/20)) ≤
      (1 + |S|) * Real.exp (-(N/8)) := by
  have hn : 0 < N := by linarith
  have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < N / (2:ℝ)^8)
  rw [Real.log_div hn.ne' (by positivity), Real.log_pow] at hl
  have h : (2:ℝ)^5 * N^2 ≤ Real.exp (N/40) := by
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast at hl ⊢
    linarith only [hl, hN, Real.log_two_lt_d9]
  have h1 : 1 ≤ Real.exp (N/40) :=
    (le_add_of_nonneg_left (by positivity : 0 ≤ N/40)).trans (Real.add_one_le_exp _)
  have he : 16 * N^2 + (3*N + |S|) ≤ (1 + |S|) * Real.exp (N/40) := by
    linarith only [h, mul_le_mul_of_nonneg_right hN hn.le, hn,
      mul_le_mul_of_nonneg_left h1 (abs_nonneg S)]
  apply (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans
  rw [mul_assoc, ← Real.exp_add, show N/40 + -(3*N/20) = -(N/8) by ring]

theorem budget_high {m h : ℕ} {b : Bool} {N a c A S : ℝ}
    (p : BudgetParams m h b N a c) (hA : 0 < A) :
    (∫ x in Real.exp a..Real.exp c,
      |deriv (gaussWeight m h b) x| * sourceMajorant A S (Real.exp a) x) ≤
      2 + A * (1 + |S|) * Real.exp (-(N / 8)) := by
  let W := wide (heatTime h) (center m h b)
  let B := 5/8 * (A * (16*N^2 + (3*N + |S|)) * Real.exp (-(3*N/20)) + 2)
  have hN := p.npos
  have hb : 0 ≤ B := by unfold B; positivity
  have hw : Continuous W := by unfold W wide; fun_prop
  have hbw : Continuous (fun v => B * W v) := continuous_const.mul hw
  have hcont : Continuous (highLogIntegrand m h b A S a) := by
    unfold highLogIntegrand scoreSlope scoreDrift scoreBell
    fun_prop
  change (∫ x in Real.exp a..Real.exp c, highIntegrand m h b A S a x) ≤ _
  rw [high_change]
  calc
    _ ≤ ∫ v in a..c, B * W v :=
      intervalIntegral.integral_mono_on p.ac (hcont.intervalIntegrable a c)
        (hbw.intervalIntegrable a c) (fun _ hx => high_point (S := S) p hA hx)
    _ ≤ B * (3/2) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (high_wide_integral p.tpos p.ac (center m h b)) hb
    _ ≤ _ := by
      have hb' : 0 ≤ A * (1 + |S|) * Real.exp (-(N/8)) := by positivity
      unfold B
      linarith only [hb', mul_le_mul_of_nonneg_left (absorb (S := S) p.large) hA.le]

end
end QQRHPrimeRootArithmetic.PartB.Compact


/-! Part B. The derivative is nonnegative all the way to the lower cutoff.
Its integral is a boundary difference. No second Gaussian tail is needed. -/
namespace QQRHPrimeRootArithmetic.PartB.Compact
open MeasureTheory
noncomputable section

private theorem logFour : Real.log 4 ≤ 2 := by
  rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem upperBoundary {m h : ℕ} {b : Bool} {N a c : ℝ}
    (p : BudgetParams m h b N a c) :
    gaussWeight m h b (Real.exp c) * (Real.log 4 * Real.exp c) ≤
      2 * Real.exp (-(N / 8)) := by
  rw [mul_left_comm]
  have hb := p.boundary_tail (v := c) (Or.inr le_rfl)
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4))).trans
    (mul_le_mul logFour hb (abs_nonneg _) (by norm_num))

theorem lowTail {m h : ℕ} {b : Bool} {N a c : ℝ} (p : BudgetParams m h b N a c) :
    (∫ x in (1 : ℝ)..Real.exp a, |deriv (gaussWeight m h b) x| * (Real.log 4 * x)) ≤
      2 * Real.exp (-(N / 8)) := by
  let f := gaussWeight m h b
  let T := Real.exp a
  have ht := p.tpos
  have hT : 1 ≤ T := (le_add_of_nonneg_left p.apos.le).trans (Real.add_one_le_exp a)
  have incl : Set.uIcc 1 T ⊆ Set.Ioi (0 : ℝ) := by
    rw [Set.uIcc_of_le hT]
    exact fun _ hx => zero_lt_one.trans_le hx.1
  have hc : ContinuousOn (deriv f) (Set.uIcc 1 T) :=
    (gaussWeight_deriv_continuous m h b).mono incl
  have hd : (∫ x in (1 : ℝ)..T, deriv f x) = f T - f 1 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) (f' := deriv f)
      ?_ hc.intervalIntegrable
    intro x hx
    exact ((gaussWeight_smooth m h b).differentiableOn_one.differentiableAt
      (isOpen_Ioi.mem_nhds (incl hx))).hasDerivAt

  have he : f T * T ≤ Real.exp (-(N/8)) :=
    (le_abs_self _).trans (p.boundary_tail (v := a) (Or.inl le_rfl))
  calc
    _ ≤ ∫ x in (1 : ℝ)..T, (2 * T) * deriv f x := by
      have hleft : ContinuousOn (fun x => |deriv f x| * (Real.log 4 * x)) (Set.uIcc 1 T) :=
        hc.abs.mul (continuousOn_const.mul continuousOn_id)
      have hright : ContinuousOn (fun x => (2 * T) * deriv f x) (Set.uIcc 1 T) :=
        continuousOn_const.mul hc
      refine intervalIntegral.integral_mono_on hT hleft.intervalIntegrable
        hright.intervalIntegrable ?_
      intro x hx
      have hx0 : 0 < x := zero_lt_one.trans_le hx.1
      have hl : Real.log x ≤ a := (Real.log_le_iff_le_exp hx0).mpr hx.2
      have hdrift : scoreDrift m h b (Real.log x) ≤ -(1/2) := by
        unfold scoreDrift
        rw [div_le_iff₀ (by positivity)]
        linarith only [hl, p.left, p.ylo, p.thi, p.large]
      have hpos : 0 ≤ scoreSlope m h b (Real.log x) := by
        unfold scoreSlope
        exact mul_nonneg (by linarith only [hdrift]) (by unfold scoreBell; positivity)
      have hd' := gaussWeight_deriv_exp m h b (Real.log x)
      rw [Real.exp_log hx0] at hd'
      have hn : 0 ≤ deriv f x := by
        apply le_of_mul_le_mul_left _ hx0
        rw [mul_zero]
        change 0 ≤ x * deriv (gaussWeight m h b) x
        rw [hd']
        exact mul_nonneg (Real.exp_pos _).le hpos
      change |deriv f x| * (Real.log 4 * x) ≤ (2 * T) * deriv f x
      rw [abs_of_nonneg hn, mul_comm (deriv f x)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul logFour hx.2 hx0.le (by norm_num)) hn
    _ = 2 * (f T * T - f 1 * T) := by
      rw [intervalIntegral.integral_const_mul, hd, mul_assoc, mul_comm T, sub_mul]
    _ ≤ _ := by
      have hf : 0 ≤ f 1 * T := by unfold f gaussWeight T; positivity
      exact mul_le_mul_of_nonneg_left ((sub_le_self _ hf).trans he) (by norm_num)


-- Use the width inequalities already at m ≥ 64.
private theorem log_primeCut (m : ℕ) :
    Real.log (primeCut m) = 4 * (m : ℝ) ^ 2 * Real.log 2 := by
  unfold primeCut
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  push_cast
  rfl

private theorem parameters_of_width {m h : ℕ} (hm : (64 : ℝ) ≤ m)
    (hh : h ∈ widths m) (b : Bool) :
    BudgetParams m h b ((m : ℝ)^2) (2 * (m : ℝ)^2 / 3) (Real.log (primeCut m)) := by
  obtain ⟨_,_,hl,hu⟩ := Finset.mem_filter.mp hh
  have hlo : (4 : ℝ) * m ≤ (h : ℝ)^2 := by exact_mod_cast hl
  have hup : (4 : ℝ) * h ≤ m := by exact_mod_cast hu
  have hm0 : (0 : ℝ) < m := by linarith
  have hm2 : (1024 : ℝ) ≤ (m : ℝ)^2 :=
    (by norm_num : (1024 : ℝ) ≤ 64^2).trans (pow_le_pow_left₀ (by norm_num) hm 2)
  have ht : heatTime h = (h : ℝ)^2 / 4 + 1 / 8 := by
    unfold heatTime timeParam
    push_cast
    rfl
  have hu2 := pow_le_pow_left₀ (by positivity) hup 2
  have hcen : center m h b = (m : ℝ) ^ 2 +
      (if b then (h : ℝ) / (2 * (m : ℝ)) else 0) := by
    cases b <;> simp [center, centerParam]
  have hrat : (h : ℝ) / (2 * (m : ℝ)) ≤ 1 / 8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine ⟨hm2, by linarith, by linarith, ?_, ?_, rfl, ?_, ?_⟩
  · rw [hcen]
    apply le_add_of_nonneg_right
    split <;> positivity
  · rw [hcen]
    apply add_le_add le_rfl
    split
    · exact hrat
    · norm_num
  · rw [log_primeCut]
    have hlog : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith only [mul_le_mul_of_nonneg_left hlog (sq_nonneg (m : ℝ))]
  · rw [log_primeCut]
    have hlog : Real.log 2 ≤ (3 : ℝ) / 4 := by linarith [Real.log_two_lt_d9]
    linarith only [mul_le_mul_of_nonneg_left hlog (sq_nonneg (m : ℝ))]

/-- Every m beyond this explicit threshold works for every allowed width and shift. -/
theorem budgetAt {A S : ℝ} (hA : 0 < A) {m : ℕ}
    (hm : max 64 (Real.sqrt (8 * Real.log (8 + A * (1 + |S|)))) ≤ (m : ℝ))
    {h : ℕ} (hh : h ∈ widths m) (b : Bool) :
    ∃ T : ℝ, (40 : ℝ) ^ 8 ≤ T ∧ T ≤ primeCut m ∧ gaussianBudget A S T m h b ≤ 3 := by
  let N := (m : ℝ)^2
  let a := 2 * N / 3
  let c := Real.log (primeCut m)
  have hm' : (64 : ℝ) ≤ m := (le_max_left _ _).trans hm
  have hL := (Real.sqrt_le_iff.mp ((le_max_right _ _).trans hm)).2
  have p : BudgetParams m h b N a c := parameters_of_width hm' hh b
  have hp : (0 : ℝ) < primeCut m := by unfold primeCut; positivity
  have hX : Real.exp c = primeCut m := Real.exp_log hp
  have hT : (40 : ℝ)^8 ≤ Real.exp a := by
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_pow]
    push_cast
    linarith only [p.left, p.large, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 40)]
  have hTX : Real.exp a ≤ primeCut m := (Real.exp_le_exp.mpr p.ac).trans hX.le
  refine ⟨Real.exp a, hT, hTX, ?_⟩
  have he : (8 + A * (1 + |S|)) * Real.exp (-(N / 8)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul]
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    unfold N
    linarith only [hL]
  have h₁ := budget_main p
  have h₂ := upperBoundary p
  have h₃ := lowTail p
  have h₄ := budget_high (A := A) (S := S) p hA
  rw [hX] at h₁ h₂ h₄
  simp only [gaussianBudget]
  linarith only [he, h₁, h₂, h₃, h₄]

theorem budget : GaussianBudget := by
  intro A S hA
  obtain ⟨k, hk⟩ := exists_nat_ge (max 64 (Real.sqrt (8 * Real.log (8 + A * (1 + |S|)))))
  exact ⟨k, fun m hm _ hh b => budgetAt (S := S) hA (hk.trans (Nat.cast_le.mpr hm)) hh b⟩

/-- Apply the interval certificates at the actual score parameters. -/
theorem rounding : TermRounding := by
  intro m _ h _ b
  have ht : 0 < timeParam h := by unfold timeParam; positivity
  refine ⟨(Enclosure.mainTracks (timeParam h) (centerParam m h b)).accurate (scale_pos m), ?_⟩
  intro p hp
  have hp' : Nat.Prime p := (Finset.mem_filter.mp hp).2
  exact (Enclosure.primeTracks _ (centerParam m h b) ht p hp'.two_le).accurate (scale_pos m)

-- Each summand costs one unit. Reserve the unused index 1 for the main term.
private theorem sampleCount (m : ℕ) :
    1 + (fullPrimes m).card ≤ 2 ^ (4 * m ^ 2) := by
  let X : ℕ := 2 ^ (4 * m ^ 2)
  have sub : fullPrimes m ⊂ Finset.Icc 1 X := by
    refine ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨hr, hprime⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨hprime.pos, Nat.le_of_lt_succ (Finset.mem_range.mp hr)⟩
    · intro hs
      have h1 : 1 ∈ Finset.Icc 1 X :=
        Finset.mem_Icc.mpr ⟨le_rfl, (by unfold X; positivity : 0 < X)⟩
      exact Nat.not_prime_one (Finset.mem_filter.mp (hs h1)).2
  have hc := Finset.card_lt_card sub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  rw [Nat.add_comm]
  exact hc

private theorem scaleHalf (m : ℕ) :
    (((scale m : ℤ) / 2 : ℤ) : ℝ) = (scale m : ℝ) / 2 := by
  have hd : (2 : ℤ) ∣ (scale m : ℤ) := by
    rw [scale, Nat.cast_pow, Nat.cast_ofNat]
    exact dvd_pow_self _ (Nat.succ_ne_zero (4 * m ^ 2 + 5))
  apply (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).2
  exact_mod_cast Int.ediv_mul_cancel hd

open Enclosure in
theorem roundingError {m h : ℕ} (hm : 1024 ≤ m) (hh : h ∈ widths m) (b : Bool) :
    |(sample m h b : ℝ) - (scale m : ℝ) * raw m h b| ≤ (scale m : ℝ) / 64 := by
  let a := (rounded (scale m) (mainTerm (timeParam h) (centerParam m h b)) : ℝ) -
    (scale m : ℝ) * exactMain m h b
  let f := fun p : ℕ =>
    (rounded (scale m) (primeTerm (timeParam h) (centerParam m h b) p) : ℝ) -
      (scale m : ℝ) * exactPrime m h b p
  obtain ⟨ha,hp⟩ := rounding m hm h hh b
  have hf : |∑ p ∈ fullPrimes m, f p| ≤ ((fullPrimes m).card : ℝ) := calc
    _ ≤ ∑ p ∈ fullPrimes m, |f p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ fullPrimes m, (1 : ℝ) := Finset.sum_le_sum fun p h => (hp p h).2
    _ = _ := by simp
  have eq : (sample m h b : ℝ) - (scale m : ℝ) * raw m h b =
      a - ∑ p ∈ fullPrimes m, f p := by
    simp only [sample, sampleOn, raw, a, f, Int.cast_sub, Int.cast_sum, scaleHalf,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [eq]
  calc
    _ ≤ |a| + |∑ p ∈ fullPrimes m, f p| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le a (-(∑ p ∈ fullPrimes m, f p))
    _ ≤ 1 + ((fullPrimes m).card : ℝ) := add_le_add ha.2 hf
    _ ≤ (↑(2 ^ (4 * m ^ 2) : ℕ) : ℝ) := by exact_mod_cast sampleCount m
    _ = _ := by
      rw [show scale m = 2 ^ (4 * m ^ 2) * 64 from pow_add (2:ℕ) (4 * m ^ 2) 6, Nat.cast_mul,
        Nat.cast_ofNat, mul_div_cancel_right₀ _ (by norm_num : (64:ℝ) ≠ 0)]

-- Bernoulli with denominators cleared, using only natural arithmetic.
private theorem bern (k n : ℕ) : (k + n) * k ^ n ≤ k * (k + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (k + n + 1) * k ≤ (k + n) * (k + 1) := by
      rw [Nat.add_mul, Nat.mul_add (k + n) k 1, Nat.one_mul, Nat.mul_one]
      exact Nat.add_le_add le_rfl (Nat.le_add_right k n)
    calc
      _ = ((k + n + 1) * k) * k ^ n := by
        rw [pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm (k + n.succ) (k ^ n) k,
          Nat.add_succ k n, Nat.succ_eq_add_one]
      _ ≤ ((k + n) * (k + 1)) * k ^ n := Nat.mul_le_mul_right _ h
      _ = ((k + n) * k ^ n) * (k + 1) := Nat.mul_right_comm _ _ _
      _ ≤ (k * (k + 1) ^ n) * (k + 1) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ, Nat.mul_assoc]

-- At the actual exponent k(k+1), Bernoulli already gives the factor
-- k+2. Only k=1 needs a separate check, where the factor is exactly 4.
private theorem belowThreshold {s u : ℕ} (hu : u < 4 * s) :
    thresholdIndex s u = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold thresholdIndex
  apply Finset.sup_le
  intro k hk
  obtain ⟨_, hp, hbad⟩ := Finset.mem_filter.mp hk
  have hfour : 4 * k ^ (k * (k + 1)) ≤ (k + 1) ^ (k * (k + 1)) := by
    by_cases h : k = 1
    · subst k
      decide
    have h2 : 2 ≤ k := lt_of_le_of_ne (show 1 ≤ k from hp) (Ne.symm h)
    have h4 : k * 4 ≤ k + k * (k + 1) := calc
      k * 4 = k * 3 + k := Nat.mul_succ k 3
      _ = k + k * 3 := Nat.add_comm _ _
      _ ≤ _ := Nat.add_le_add le_rfl (Nat.mul_le_mul_left k (Nat.succ_le_succ h2))
    apply le_of_mul_le_mul_left _ hp
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ h4).trans (bern k (k * (k + 1)))
  apply False.elim
  apply not_lt_of_ge hbad
  calc
    _ < (4 * s) * k ^ (k * (k + 1)) := Nat.mul_lt_mul_of_pos_right hu (by positivity)
    _ = s * (4 * k ^ (k * (k + 1))) := by rw [Nat.mul_comm 4 s, Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left s hfour

-- Both the slope proof and the box proof start with a zero in the open strip.
theorem stripZero {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1)
    (hz : riemannZeta s = 0) : AWPIRH.NontrivialZero s := by
  refine ⟨hz, ?_, ?_⟩
  · rintro ⟨n, hn⟩
    have hre := congrArg Complex.re hn
    simp [Complex.mul_re] at hre
    linarith only [h0, hre, (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  · intro hs
    rw [hs, Complex.one_re] at h1
    exact (lt_irrefl _ h1)

theorem heightFromStrip : LowHeightExclusion := by
  intro T s hs
  obtain ⟨h0,h1,_,hz⟩ := hs
  have hζ : riemannZeta s = 0 := by
    simpa only [DirichletCharacter.LFunction_modOne_eq] using hz
  exact lt_of_not_ge fun hsmall =>
    AngularMaster.actual_xi_ne_zero_of_low_height h0.le h1.le hsmall
      (AWPIRH.xi_zero_of_nontrivialZero (stripZero h0 h1 hζ))

-- At unit or greater heat time the same Gaussian also bounds the
-- first derivative with coefficient 1. Its integrated mass is ≤ 3/2.
open RHRed.Box

-- For x = r*d, use (x-2)² and (9*x+2)² to bound the two signs
-- with one square each. The combined variation is 2 + (9/4)(3/2).
private theorem profile {r d : ℝ} (hr : 1 ≤ r) :
    |1 / 2 + d| ≤ Real.exp ((r*d)^2 / 2) ∧
    r * |d ^ 2 + d / 2 - 1 / (2 * r ^ 2)| ≤ 9 / 4 * Real.exp ((r*d)^2 / 2) := by
  have hr0 := zero_lt_one.trans_le hr
  have hsq : r ≤ r^2 := by rw [sq]; exact le_mul_of_one_le_right hr0.le hr
  have hd : r * d^2 ≤ (r*d)^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg d)
  have he := Real.add_one_le_exp ((r*d)^2 / 2)
  constructor
  · have hd' := (le_mul_of_one_le_left (sq_nonneg d) hr).trans hd
    exact abs_le.mpr ⟨by linarith only [he, hd', sq_nonneg (d+1)],
      by linarith only [he, hd', sq_nonneg (d-1)]⟩
  · have hm : r * (1 / (2 * r^2)) ≤ 1 / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith only [hsq]
    have pull (x : ℝ) : r * |x| = |r * x| := by rw [abs_mul, abs_of_pos hr0]
    rw [pull]
    apply abs_le.mpr
    constructor
    · linarith only [he, hm, mul_nonneg hr0.le (sq_nonneg d), sq_nonneg (9*(r*d)+2)]
    · have hpos : 0 ≤ r * (1 / (2*r^2)) := by positivity
      linarith only [he, hd, sq_nonneg (r*d-2), hpos]

private theorem waveControl {m h : ℕ} (ht : 1 ≤ heatTime h) (b : Bool) (x : ℝ) :
    Real.sqrt (heatTime h) * |scoreSlope m h b x| ≤ 1 ∧
    Real.sqrt (heatTime h) * |scoreBend m h b x| ≤
      9 / 4 * wide (heatTime h) (center m h b) x := by
  let r := Real.sqrt (heatTime h)
  let d := scoreDrift m h b x
  let H := scoreBell m h b x
  let W := wide (heatTime h) (center m h b) x
  have ht0 : 0 < heatTime h := by linarith
  have hr : 1 ≤ r := by simpa [r] using Real.sqrt_le_sqrt ht
  have hr2 : r ^ 2 = heatTime h := Real.sq_sqrt ht0.le
  have hH : 0 ≤ H := by unfold H scoreBell; positivity
  have hW : Real.exp ((r*d)^2 / 2) * H = W := by
    have hex : (r*d)^2 / 2 + -((x - center m h b)^2) / (4 * heatTime h) =
        -(1 / (8 * heatTime h)) * (x - center m h b)^2 := by
      rw [mul_pow, hr2]
      unfold d scoreDrift
      field_simp
      ring
    unfold H W scoreBell wide
    rw [← mul_div_assoc, ← Real.exp_add, hex]
  have hn : r * W ≤ 1 := by
    unfold W wide
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have he : Real.exp (-(1 / (8 * heatTime h)) * (x - center m h b) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (by positivity)) (sq_nonneg _))
    have hrle : r ≤ Real.sqrt (4 * Real.pi * heatTime h) :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_left ht0.le (by linarith [Real.pi_gt_three]))
    exact (mul_le_of_le_one_right (zero_le_one.trans hr) he).trans (by simpa using hrle)
  obtain ⟨h₁,h₂⟩ := profile (d := d) hr
  rw [hr2] at h₂
  constructor
  · unfold scoreSlope
    rw [abs_mul, abs_neg, abs_of_nonneg hH]
    have h := mul_le_mul_of_nonneg_right h₁ hH
    rw [hW] at h
    exact (mul_le_mul_of_nonneg_left h (zero_le_one.trans hr)).trans hn
  · unfold scoreBend
    rw [abs_mul, abs_of_nonneg hH, ← mul_assoc]
    have h := mul_le_mul_of_nonneg_right h₂ hH
    rw [mul_assoc (9 / 4 : ℝ), hW] at h
    exact h

theorem variation {m h : ℕ} (ht : 1 ≤ heatTime h) (b : Bool)
    {a c : ℝ} (hac : a ≤ c) :
    Real.sqrt (heatTime h) * (|scoreSlope m h b a| + |scoreSlope m h b c| +
      ∫ x in a..c, |scoreBend m h b x|) ≤ 43 / 8 := by
  let W := wide (heatTime h) (center m h b)
  have ht0 : 0 < heatTime h := by linarith
  have hwc : Continuous W := by unfold W wide; fun_prop
  have hbc : Continuous (scoreBend m h b) := by
    unfold scoreBend scoreDrift scoreBell
    fun_prop
  have hi : Real.sqrt (heatTime h) * (∫ x in a..c, |scoreBend m h b x|) ≤ 9 / 4 * (3 / 2) := by
    rw [← intervalIntegral.integral_const_mul]
    calc
      _ ≤ ∫ x in a..c, 9 / 4 * W x :=
        intervalIntegral.integral_mono_on hac
          ((continuous_const.mul hbc.abs).intervalIntegrable a c)
          ((continuous_const.mul hwc).intervalIntegrable a c)
          (fun x _ => (waveControl (m := m) ht b x).2)
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (high_wide_integral ht0 hac (center m h b)) (by norm_num)
  linarith only [hi, (waveControl (m := m) ht b a).1, (waveControl (m := m) ht b c).1]

/-- One rate constant works for every box, shift and admissible width. -/
theorem waveUniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ) (hT : 2 ≤ T) (a c : ℝ),
      4 ≤ Real.exp a → a ≤ c → ∀ (m h : ℕ) (b : Bool), 1 ≤ heatTime h →
        Real.sqrt (heatTime h) * |∫ v in a..c, Real.exp v *
          deriv (gaussWeight m h b) (Real.exp v) * boxSum hT (Real.exp v)| ≤ C := by
  obtain ⟨M, hM, h⟩ := gaussWave_ibp heightFromStrip
  refine ⟨5 * M * (43 / 8), by positivity, ?_⟩
  intro T hT a c ha hac m k b ht
  have hw := mul_le_mul_of_nonneg_left (h T hT a c ha hac m k b)
    (Real.sqrt_nonneg (heatTime k))
  rw [mul_left_comm (Real.sqrt (heatTime k)) (5 * M)] at hw
  exact hw.trans (mul_le_mul_of_nonneg_left
    (variation (m := m) ht b hac) (by positivity))

-- Specialize just the two cached proof terms between the wave
-- estimate and EventualRaw. Every new declaration keeps its original
-- type and is submitted to the kernel with the replacement proof.
open Lean in
set_option Elab.async false in
run_cmd Lean.Elab.Command.liftCoreM do
  let mut old := ``QQRHPrimeRootArithmetic.PartB.wave_uniform
  let mut fresh := ``QQRHPrimeRootArithmetic.PartB.Compact.waveUniform
  for (src, dst) in #[
      (``QQRHPrimeRootArithmetic.PartB.wave_x_bound,
        `QQRHPrimeRootArithmetic.PartB.Compact.waveBound),
      (``QQRHPrimeRootArithmetic.PartB.eventualRaw_of_budget,
        `QQRHPrimeRootArithmetic.PartB.Compact.rawFromBudget)] do
    let some (.thmInfo th) := (← getEnv).find? src | throwError "Expected theorem {src}"
    let body := th.value.replace fun e => match e with
      | .const n us => if n == old then some (.const fresh us) else none
      | _ => none
    let usedNames := body.getUsedConstants
    unless usedNames.contains fresh && !usedNames.contains old do
      throwError "Could not specialize {src} at {old}"
    addDecl (.thmDecl { th with name := dst, value := body, all := [dst] })
    old := src
    fresh := dst

-- The grid replacements apply to the common arithmetic supplier of both branches.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
run_cmd Lean.Elab.Command.liftCoreM do
  let blocks ← QQRHGrid.GridEq.lattice
  let _ ← QQRHGrid.stage (← Lean.getEnv)
    ``QQRHPrimeRootArithmetic.PartB.Compact.rawFromBudget #[
      (``IntegralPlace.exists_isLatticeLevel, blocks),
      (``Data.abs_gridParam_le, ``Data.absByCentres),
      (``Data.hasGap_gridParam, ``Data.gapByOrder),
      (``Data.gridParam_interlace, ``Data.interlaceByCounts),
      (``Data.paramsCorrespond_first_arrow, ``Data.arrowBySymmetry),
      (``Data.exists_isSteep, ``Data.steepByRank)]
  pure ()

/-- The score on just the successor suffices for the cofinal comparison. -/
theorem factor16 : PrimeRootFactor16 score := by
  obtain ⟨N, hN⟩ := QQRHGrid.eventualRaw budget
  intro L
  let n := max L (max N 1024)
  let m := PrimeSeedAdmissibility.primeChain 5 (n + 1)
  have hn : max N 1024 ≤ n := le_max_right _ _
  have hp := hn.trans (PackedJump.chainLower n)
  have hq : max N 1024 ≤ m := (hn.trans (Nat.le_succ n)).trans (PackedJump.chainLower (n + 1))
  have hm : 1024 ≤ m := (le_max_right _ _).trans hq
  refine ⟨n, le_max_left _ _, (le_max_right _ _).trans hp, ?_⟩
  change score m ≤ _
  conv_lhs => unfold score
  rw [if_neg (not_lt_of_ge hm)]
  apply Finset.sup_le
  intro h hh
  have hs : (0 : ℝ) < scale m := by exact_mod_cast scale_pos m
  have sample_lt (b : Bool) : (sample m h b).natAbs < 4 * scale m := by
    have hd := roundingError hm hh b
    have he := mul_le_mul_of_nonneg_left (hN m ((le_max_left _ _).trans hq) h hh b) hs.le
    have ha := abs_add_le ((sample m h b : ℝ) - (scale m : ℝ) * raw m h b)
      ((scale m : ℝ) * raw m h b)
    rw [sub_add_cancel, abs_mul (scale m : ℝ), abs_of_nonneg hs.le] at ha
    have hf : |(sample m h b : ℝ)| < 4 * (scale m : ℝ) := by linarith only [hs, ha, hd, he]
    have hi : |sample m h b| < 4 * (scale m : ℤ) := by exact_mod_cast hf
    rw [← Int.natCast_natAbs] at hi
    exact_mod_cast hi
  have hs4 : scale m < 4 * scale m := by
    simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right (by decide : 1 < 4) (scale_pos m)
  have hu : amplitude m h < 4 * scale m :=
    max_lt hs4 (max_lt (sample_lt false) (sample_lt true))
  rw [belowThreshold hu, Nat.mul_zero]
  exact Nat.zero_le _

end
end QQRHPrimeRootArithmetic.PartB.Compact

namespace QQRHPrimeRootArithmetic.Compact

/-- Only right-strip points need a witness slope. The first premise is
    redundant in this direction, just as in the original Part A. -/
theorem partA (K : ℕ → ℕ) :
    CX_this K → (RHMaster.CofinalSlopeQQRH → _root_.RiemannHypothesis) := by
  intro _ slopes
  apply RHNative.riemannHypothesis_of_zeroFreeRightStrip
  intro s hs h₁
  have hd : 0 < |s.re - 1 / 2| := abs_pos.mpr (sub_ne_zero.mpr hs.ne')
  obtain ⟨m, hm, hw⟩ := slopes ((|s.im| + 1) / |s.re - 1 / 2|)
    (div_pos (add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos) hd)
  have h₀ : 0 < s.re := (half_pos (show (0 : ℝ) < 1 from one_pos)).trans hs
  exact hw s h₀ h₁ ((lt_add_of_pos_right _ one_pos).trans_le ((div_le_iff₀ hd).mp hm))

/-- At the scale exp(2 / (Re z - 1/2)) a right-hand zero would give exp 2 ≤ 2. -/
theorem reflectCap : _root_.RiemannHypothesis := by
  apply RHNative.riemannHypothesis_of_zeroFreeRightStrip
  intro z hhalf hone hzeta
  have hz : z ∈ RHRed.Box.zeros (|z.im| + 1) := by
    refine ⟨(half_pos (show (0 : ℝ) < 1 from one_pos)).trans hhalf, hone,
      lt_add_of_pos_right _ one_pos, ?_⟩
    simpa only [DirichletCharacter.LFunction_modOne_eq] using hzeta
  have hd : 0 < z.re - 1/2 := sub_pos.mpr hhalf
  let y : ℝ := 2 / (z.re - 1/2)
  have hy : 4 ≤ y := (le_div_iff₀ hd).mpr (by linarith only [hone])
  have he : 4 ≤ Real.exp y := by linarith only [hy, Real.add_one_le_exp y]
  have hc := QQRHGrid.cap he hz
  rw [Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_mul] at hc
  have h₂ := (div_le_iff₀ (Real.exp_pos _)).mpr hc
  have hprod : y * (z.re - 1/2) = 2 := div_mul_cancel₀ _ hd.ne'
  rw [← Real.exp_sub, ← mul_sub, hprod] at h₂
  linarith only [h₂, Real.add_one_le_exp 2]

theorem cofinal : RHMaster.CofinalSlopeQQRH := by
  intro M _
  refine ⟨M, le_rfl, ?_⟩
  intro s h0 h1 hw hz
  have h := PartB.Compact.stripZero h0 h1 hz
  rw [reflectCap s hz h.2.1 h.2.2, sub_self, abs_zero, mul_zero] at hw
  exact (not_lt_of_ge (abs_nonneg s.im)) hw

/-- Reassemble the same score, jumps, equivalence and arithmetic witness. -/
theorem partB : CX_this PartB.score :=
  let hf := PartB.Compact.factor16
  ⟨⟨PackedJump.jump14, PackedJump.jump14Infinite,
    ⟨fun _ => reflectCap, fun _ => hf⟩⟩, hf⟩

theorem partAB : _root_.RiemannHypothesis :=
  partA PartB.score partB cofinal

theorem unified :
    (∀ K : ℕ → ℕ, CX_this K → (RHMaster.CofinalSlopeQQRH → _root_.RiemannHypothesis)) ∧
    CX_this PartB.score ∧
    RHMaster.CofinalSlopeQQRH ∧
    _root_.RiemannHypothesis :=
  ⟨partA, partB, cofinal, partAB⟩

end QQRHPrimeRootArithmetic.Compact

#check QQRHPrimeRootArithmetic.PackedJump.jump14Window
#check QQRHPrimeRootArithmetic.PackedJump.jump14Tight
#check QQRHPrimeRootArithmetic.PackedJump.jump14
#check QQRHPrimeRootArithmetic.PackedJump.jump14Infinite
#check QQRHPrimeRootArithmetic.PartB.Compact.lowTail
#check QQRHPrimeRootArithmetic.PartB.Compact.budget_high
#check QQRHPrimeRootArithmetic.PartB.Compact.budgetAt
#check QQRHPrimeRootArithmetic.PartB.Compact.variation
#check QQRHPrimeRootArithmetic.PartB.Compact.roundingError
#check QQRHPrimeRootArithmetic.PartB.Compact.factor16
#check QQRHPrimeRootArithmetic.Compact.reflectCap
#check QQRHPrimeRootArithmetic.Compact.partA
#check QQRHPrimeRootArithmetic.Compact.partB
#check QQRHPrimeRootArithmetic.Compact.partAB
#print axioms QQRHPrimeRootArithmetic.Compact.partAB
