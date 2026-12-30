import CollatzDeltaOne.Spine.Assemble
import CollatzDeltaOne.Spine.Cut
import CollatzDeltaOne.Spine.Reserve

/-!
The cut is the actual layer of 4 at depth 2QL. Group by the integer
at the cut modulo 3^Q. The suffix estimate is required only on this
one finite set. No equality of continuation weights in a cell is used.
-/

namespace CollatzDeltaOne
open Filter Topology Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

-- Share the same symbolic expressions with the window estimate. In particular,
-- specialization can match the functions before reducing any natural powers.
def cellsAt (q : ℕ) : ℕ := 3 ^ q
def depthAt (q l : ℕ) : ℕ := 2 * (q * l)

def cells : ℕ := cellsAt Q
def depth : ℕ := depthAt Q L

private theorem many_cells (q : ℕ) (hq : 4 ≤ q) :
    (50 : ℝ) ≤ (cellsAt q : ℝ) := by
  unfold cellsAt
  have hh : 50 ≤ (3:ℕ)^q :=
    le_trans (by norm_num : 50 ≤ (3:ℕ)^4) (Nat.pow_le_pow_right (by decide) hq)
  exact_mod_cast hh

theorem cells_ge : (50 : ℝ) ≤ cells :=
  many_cells Q (by unfold Q; norm_num)

private theorem cellsAt_pos (q : ℕ) : 0 < cellsAt q :=
  pow_pos (by decide : 0 < (3:ℕ)) q

def label (n : ℕ) : Fin cells :=
  ⟨n % cells, Nat.mod_lt _ (cellsAt_pos Q)⟩

def row (i : Fin cells) := (Inverse.layer depth).filter fun n => label n = i

def rowMass (i : Fin cells) : ℝ := ∑ n ∈ row i, Inverse.factor depth n

/-- Finite part of NC120. Counting only the window words suffices. -/
def RowBound : Prop := ∀ i : Fin cells,
  (3 * (cells : ℝ) - 1) * weight ≤ 2 * (cells : ℝ)^2 * rowMass i

/-- NC55 and the survival lower estimate give the mean. NC113 gives the
comparisons. NC91 with the constant mark gives the final lower estimate
since dropping all upper tests can only add nonnegative weights. -/
def RankComparison : Prop :=
  ∃ (g : Fin cells → ℝ) (b e : ℕ → ℝ),
    (91/1000 : ℝ) * cells ≤ ∑ i, g i ∧
    (∀ n ∈ Inverse.layer depth, Reserve.Comparison (g (label n)) (b n) (e n)) ∧
    ∀ n ∈ Inverse.layer depth, ∀ᶠ k : ℕ in atTop,
      b n ≤ Inverse.atNode (2*k) n + 1/10000

private theorem row_sum (u : Fin cells → ℝ) :
    (∑ i, rowMass i * u i) =
      ∑ n ∈ Inverse.layer depth, Inverse.factor depth n * u (label n) := by
  simp only [rowMass, row, sum_mul, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun n _ => by simp [ite_mul]

private theorem simultaneous (S : Finset ℕ) (p : ℕ → ℕ → Prop)
    (h : ∀ n ∈ S, ∀ᶠ k in atTop, p n k) :
    ∀ᶠ k in atTop, ∀ n ∈ S, p n k := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    have hs := ih (fun n hn => h n (mem_insert.mpr (Or.inr hn)))
    filter_upwards [h a (mem_insert_self _ _),hs] with k ha hk
    intro n hn
    rcases mem_insert.mp hn with rfl | hn
    · exact ha
    · exact hk n hn

theorem even_floor (hr : RowBound) (hc : RankComparison) :
    ∀ᶠ k : ℕ in atTop, kappa ≤ Inverse.weight (depth + 2*k) := by
  obtain ⟨g,b,e,hg,hc,hb⟩ := hc
  have hm := Reserve.lower_sum rowMass g cells_ge weight_pos.le hr hg
  rw [row_sum (fun i => Reserve.floorValue (g i))] at hm
  have hall := simultaneous (Inverse.layer depth)
    (fun n k => b n ≤ Inverse.atNode (2*k) n + 1/10000) hb
  filter_upwards [hall] with k hk
  rw [Inverse.cut]
  refine hm.trans (sum_le_sum ?_)
  intro n hn
  have hv : 0 ≤ Inverse.atNode (2*k) n := by
    unfold Inverse.atNode
    exact sum_nonneg fun x _ => Inverse.factor_nonneg (2*k) x
  exact mul_le_mul_of_nonneg_left
    (Reserve.floor_le (hc n hn) hv (hk n hn)) (Inverse.factor_nonneg _ _)

theorem cofinal (hr : RowBound) (hc : RankComparison) : CofinalWeight := by
  intro ε he
  refine frequently_atTop.2 ?_
  intro N
  obtain ⟨k,hk,hN⟩ := ((even_floor hr hc).and (eventually_ge_atTop N)).exists
  refine ⟨depth + 2*k, ?_, (sub_le_self kappa he.le).trans hk⟩
  exact hN.trans ((show k ≤ 2*k by omega).trans
    (Nat.le_add_left _ _))

end
end CollatzDeltaOne
