import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
E01. Finite rational L1 search profiles for the actual ZETA7 determinant route.
Prepared B-Tier source; uncompiled. A numerical score is not a proof of
profile domination. No seed search or new research axiom is supplied.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Zeta7Spine.L1RNG

structure ProfileCell where
  left : ℚ
  right : ℚ
  height : ℚ

structure RationalProfile where
  cells : List ProfileCell

namespace RationalProfile

abbrev Index (P : RationalProfile) := Fin P.cells.length

def cell (P : RationalProfile) (i : P.Index) : ProfileCell :=
  P.cells.get i

def width (P : RationalProfile) (i : P.Index) : ℚ :=
  (P.cell i).right - (P.cell i).left

def height (P : RationalProfile) (i : P.Index) : ℚ :=
  (P.cell i).height

/-- Exact rational integral of a nonnegative disjoint step profile. -/
def norm (P : RationalProfile) : ℚ :=
  ∑ i : P.Index, P.height i * P.width i

structure Valid (P : RationalProfile) : Prop where
  left_nonneg : ∀ i : P.Index, 0 ≤ (P.cell i).left
  ordered : ∀ i : P.Index, (P.cell i).left ≤ (P.cell i).right
  right_le_cut : ∀ i : P.Index, (P.cell i).right ≤ (1 : ℚ) / 5
  height_nonneg : ∀ i : P.Index, 0 ≤ P.height i
  disjoint : ∀ i j : P.Index, i ≠ j →
    (P.cell i).right ≤ (P.cell j).left ∨
      (P.cell j).right ≤ (P.cell i).left
  total_width : (∑ i : P.Index, P.width i) = (1 : ℚ) / 5

theorem width_nonneg (P : RationalProfile) (h : P.Valid)
    (i : P.Index) : 0 ≤ P.width i :=
  sub_nonneg.mpr (h.ordered i)

theorem norm_nonneg (P : RationalProfile) (h : P.Valid) :
    0 ≤ P.norm := by
  unfold norm
  exact Finset.sum_nonneg (fun i _ =>
    mul_nonneg (h.height_nonneg i) (P.width_nonneg h i))

theorem norm_cast (P : RationalProfile) :
    (P.norm : ℝ) =
      ∑ i : P.Index, (P.height i : ℝ) * (P.width i : ℝ) := by
  simp [norm]

end RationalProfile

/-- The conservative energy threshold of the retained ZETA7 receiver. -/
def energyThreshold : ℚ := 25493 / 72000

/-- Raw finite data only. No theorem-valued fields or real-valued oracle. -/
structure Seed where
  generatorCode : List ℕ
  rankRuleCode : List ℕ
  profile : RationalProfile
  exceptionalBudget : ℚ

def Seed.score (s : Seed) : ℚ :=
  s.profile.norm + s.exceptionalBudget

def Seed.scoreGate (s : Seed) : Bool :=
  decide (s.score < energyThreshold)

theorem Seed.scoreGate_iff (s : Seed) :
    s.scoreGate = true ↔ s.score < energyThreshold := by
  simp [Seed.scoreGate]

end Zeta7Spine.L1RNG
