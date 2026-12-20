import KTheta6N.KINGS_GP_ZETA5_KTHETA_ANCHOR.Spine.Entries
import KTheta6N.KINGS_GP_ZETA5_KTHETA_ANCHOR.Spine.CapWindow
import KTheta6N.KINGS_GP_ZETA5_KTHETA_ANCHOR.Spine.Minimizers
import KTheta6N.KINGS_GP_ZETA5_KTHETA_ANCHOR.Analytic
import KTheta6N.KINGS_GP_ZETA5_KTHETA_ANCHOR.Additional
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

theorem Lines.edges (a : Lines) {x : ℝ} (h : a.bounds x) :
    ∀ᶠ n in atTop, 0 < a.s n ∧ 0 < a.t n ∧ (a.lower n : ℝ) < x ∧ x < (a.upper n : ℝ) ∧
      x - a.lower n < 1 / (2 : ℝ)^(62*n) ∧ (a.upper n : ℝ) - x < 1 / (2 : ℝ)^(62*n) := by
  filter_upwards [h] with n hn
  obtain ⟨hL,hs,ht,hp,hq⟩ := hn
  have hbit : (0 : ℚ) < 64^(9*n) := by positivity
  have hsp : 0 < a.s n := pos_of_mul_pos_right (hbit.trans_le hs) hL.le
  have htp : 0 < a.t n := pos_of_mul_pos_right (hbit.trans_le ht) hL.le
  exact ⟨hsp, htp, Schedule.zeros (oriented hL hs ht hp hq) hsp (neg_lt_zero.mpr htp) hp.1 hq.1⟩

theorem Lines.readout (a : Lines) {x : ℝ} (h : a.bounds x) :
    Anchor.Readout x (a.lower ∘ Schedule.order) (a.upper ∘ Schedule.order) := by
  apply Schedule.readout
  filter_upwards [a.edges h] with n hn
  exact hn.2.2

def Lines.diagonals (a : Lines) : Prop :=
  Diagonal.cofinal (a.lower ∘ Schedule.order) (a.upper ∘ Schedule.order)
    (a.s ∘ Schedule.order) (a.t ∘ Schedule.order)

theorem Lines.diagonal_iff (a : Lines) {x : ℝ} (h : a.bounds x) :
    Anchor.H3 x ↔ a.diagonals := by
  unfold Lines.diagonals
  apply Diagonal.BX32_diagonal (a.readout h)
  filter_upwards [Schedule.order_tendsto.eventually (a.edges h)] with j hj
  have ho : a.lower (Schedule.order j) < a.upper (Schedule.order j) := by
    exact_mod_cast hj.2.2.1.trans hj.2.2.2.1
  exact ⟨ho, hj.1, hj.2.1⟩

/-- Take the canonical numerator and positive denominator of the lower
rational root at the scheduled order. There is no independent approximation
hypothesis for this choice. -/
def Lines.U (a : Lines) (j : ℕ) : ℤ := (a.lower (Schedule.order j)).num
def Lines.V (a : Lines) (j : ℕ) : ℤ := (a.lower (Schedule.order j)).den

theorem Lines.accurate (a : Lines) {x : ℝ} (h : a.bounds x) :
    Stability.Accurate x (Stability.ratio a.U a.V) := by
  intro ε he
  obtain ⟨N,hN⟩ := a.readout h ε he
  refine ⟨N,?_⟩
  intro j hj
  obtain ⟨hl,_,hsmall,_⟩ := hN j hj
  have hr : Stability.ratio a.U a.V j = ((a.lower (Schedule.order j)) : ℝ) := by
    unfold Stability.ratio Lines.U Lines.V
    rw [Int.cast_natCast, Rat.cast_def]
  change (a.lower (Schedule.order j) : ℝ) ≤ x at hl
  rw [hr, abs_of_nonneg (sub_nonneg.mpr hl)]
  exact hsmall

theorem Lines.residue_iff (a : Lines) {x : ℝ} (h : a.bounds x) :
    Anchor.H3 x ↔ Stability.Residues a.U a.V := by
  have hv : ∀ j, 0 < a.V j := by
    intro j
    unfold Lines.V
    exact_mod_cast (a.lower (Schedule.order j)).den_pos
  exact Stability.BX04 hv (a.accurate h)

/-- The identity, residue and fixed-lag tests use the same pair of forms.
The determinant test below uses minimizers at the lower zeros. -/
theorem zeta5_tests (a : Lines) (h : a.bounds β) (s : Lag.Selection)
    (hb : ∀ j, |Lag.err s (Stability.ratio a.U a.V j) j| =
      Anchor.score (Anchor.cap j) (Stability.ratio a.U a.V j))
    (hd : Lag.DistinctOnDrop s) :
    (Anchor.H3 β ↔ a.diagonals) ∧
    (a.diagonals ↔ Stability.Residues a.U a.V) ∧
    (Stability.Residues a.U a.V ↔ Lag.Pass s) ∧
    (Lag.Pass s → Farey.P3 β) := by
  have he := a.diagonal_iff h
  have hr := a.residue_iff h
  have hl := Lag.fixed_lag_of_minimizers s (a.accurate h) hb hd
  exact ⟨he, he.symm.trans hr, hr.symm.trans hl, fun hp => Farey.H3_to_P3 (hl.mpr hp)⟩

/-- BX04, BX14 and BX32 with the minimizing sequence supplied by the
least-denominator construction, even at indices having a zero residue. -/
theorem zeta5_selected (a : Lines) (h : a.bounds β) :
    ∃ s : Lag.Selection, (∀ j, Minimizers.Best (Anchor.cap j) (a.U j) (a.V j) (s.p j) (s.q j)) ∧
      (Anchor.H3 β ↔ a.diagonals) ∧
      (a.diagonals ↔ Stability.Residues a.U a.V) ∧
      (Stability.Residues a.U a.V ↔ Lag.Pass s) ∧
      (Lag.Pass s → Farey.P3 β) := by
  have hv : ∀ j, 0 < a.V j := by
    intro j
    unfold Lines.V
    exact_mod_cast (a.lower (Schedule.order j)).den_pos
  obtain ⟨s,hbest,hscore,hdrop⟩ := Minimizers.select a.U a.V hv
  exact ⟨s,hbest,zeta5_tests a h s hscore hdrop⟩

/-- The two-entry pole sums of §4 and the two-direction certificates of
§32 may use different orders and rational numbers at every cap. Both
give the same cofinal criterion through H3 at the fixed anchor. -/
theorem zeta5_schedules (a : Lines) (h : a.bounds β) (he : Entries.Bounds β) :
    (Stability.Residues Entries.U Entries.V ↔ a.diagonals) ∧
    (Stability.Residues Entries.U Entries.V → Farey.P3 β) :=
  ⟨(Entries.BX04 he).symm.trans (a.diagonal_iff h),
    fun hr => Farey.H3_to_P3 ((Entries.BX04 he).mpr hr)⟩

/-- The cofinal test is equivalent to the fixed threshold. Its existence
is not an assumption of the equivalence or a conclusion without H3. -/
theorem zeta5_anchor (a : Lines) (h : a.bounds β) :
    (Anchor.H3 β ↔ Anchor.Witnesses (a.lower ∘ Schedule.order) (a.upper ∘ Schedule.order)) ∧
    (Anchor.H3 β → Farey.P3 β) :=
  ⟨Anchor.BX32 (a.readout h), Farey.H3_to_P3⟩

end
end KThetaAnchor
