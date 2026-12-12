import KTheta6N.KINGS_GP_ZETA5_KTHETA_ANCHOR.Spine.Schedule
import KTheta6N.KINGS_GP_ZETA5_KTHETA_ANCHOR.Spine.Parity
import KTheta6N.KINGS_GP_ZETA5_KTHETA_ANCHOR.Spine.Rank
import KTheta6N.KINGS_GP_ZETA5_KTHETA_ANCHOR.Spine.Separation
import KTheta6N.KINGS_GP_ZETA5_KTHETA_ANCHOR.Spine.Transport
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
Selected BX implications for the fixed 6n pencil. The quantified hypotheses
are part of each theorem. WX01 is the assertion that the witnesses exist.
-/

open Filter
namespace KThetaAnchor
noncomputable section

def β : ℝ := (riemannZeta (5 : ℂ)).re

/-- Fixed rank asymptotics imply the exact parity rule and a strict
unit step on the intersections. The two radii are those of ranks 1 and 2. -/
theorem rank_to_jump (a : Rank.Inputs) (hκ : 0 < a.κ) :
    let d := fun n => |a.root 0 n - a.β|
    let e := fun n => |a.root 1 n - a.β|
    (∀ k : ℕ, 0 < k →
      ((∀ᶠ n in atTop, Parity.closedBracket a.β d e (n+k) ⊆ Parity.bracket a.β d e n) ↔
        k % 2 = 0)) ∧
    (∀ᶠ n in atTop, Parity.pair a.β d e (n+1) ⊂ Parity.pair a.β d e n) := by
  let d := fun n => |a.root 0 n - a.β|
  let e := fun n => |a.root 1 n - a.β|
  have h : Parity.Ratios d e (Real.exp (-a.κ)) :=
    Parity.of_edge_limits (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hκ))
      (Rank.distanceConst_pos a 0) (mul_pos (by norm_num : (0 : ℝ) < 8)
        (Rank.distanceConst_pos a 1)) (Rank.edgeScale_pos a) (Rank.edgeScale_ratio a)
      (Rank.edge_near a) (Rank.edge_far a)
  exact ⟨Parity.fixed_jump_iff_even a.β h, Parity.paired_step a.β h⟩

/-- The arithmetic consequence of the spectral and signed polynomial bounds. -/
theorem zeta5_separation (h : Separation.SpectralData β (151/125) (5628/100)) :
    Separation.CapGap β 280 ∧ Separation.MultiplicativeGap β 279 ∧ Irrational β :=
  Separation.bx30 h

open TwoDirections

/-- Two ordered rational directions, with the input loss estimate still explicit. -/
structure Lines where
  p : ℕ → ℚ
  q : ℕ → ℚ
  s : ℕ → ℚ
  t : ℕ → ℚ
  L : ℕ → ℚ

def Lines.bounds (a : Lines) (x : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop,
    0 < a.L n ∧ 64^(9*n) ≤ a.L n * a.s n ∧ 64^(9*n) ≤ a.L n * a.t n ∧
    small n (a.L n) (value (a.p n) (a.s n) x) ∧
    small n (a.L n) (value (a.q n) (-a.t n) x)

def Lines.lower (a : Lines) (n : ℕ) := Schedule.lo (a.p n) (a.s n) (a.q n) (-a.t n)
def Lines.upper (a : Lines) (n : ℕ) := Schedule.hi (a.p n) (a.s n) (a.q n) (-a.t n)

theorem Lines.readout (a : Lines) {x : ℝ} (h : a.bounds x) :
    Anchor.Readout x (a.lower ∘ Schedule.order) (a.upper ∘ Schedule.order) := by
  apply Schedule.readout
  filter_upwards [h] with n hn
  obtain ⟨hL,hs,ht,hp,hq⟩ := hn
  have hbit : (0 : ℚ) < 64^(9*n) := by positivity
  have hsp : 0 < a.s n := pos_of_mul_pos_right (hbit.trans_le hs) hL.le
  have htp : 0 < a.t n := pos_of_mul_pos_right (hbit.trans_le ht) hL.le
  exact Schedule.zeros (oriented hL hs ht hp hq) hsp (neg_lt_zero.mpr htp) hp.1 hq.1

/-- The cofinal test is equivalent to the fixed threshold. Its existence
is not an assumption of the equivalence or a conclusion without H3. -/
theorem zeta5_anchor (a : Lines) (h : a.bounds β) :
    (Anchor.H3 β ↔ Anchor.Witnesses (a.lower ∘ Schedule.order) (a.upper ∘ Schedule.order)) ∧
    (Anchor.H3 β → Farey.P3 β) :=
  ⟨Anchor.BX32 (a.readout h), Farey.H3_to_P3⟩

end
end KThetaAnchor
