import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT.Spine.Expansion

/-!
# Exact loss from deleting the off-line zeros

The critical sum is taken over all distinct centered roots with an indicator.
In particular, a central zero contributes its full multiplicity divided by a.
The off-line sum is proved convergent before it is used to detect a zero.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandReadout

namespace Completion

variable {Z : ℂ → Prop} (D : Completion Z)

/-- Critical-line contribution with no pairing of positive and negative heights. -/
def rrLine (a : ℝ) (i : D.Root) : ℝ :=
  if i.val.re = 0 then (D.mass i : ℝ) * (a / (a^2 + i.val.im^2)) else 0

def rrOff (a : ℝ) (i : D.Root) : ℝ :=
  if i.val.re = 0 then 0 else D.rrPole a i

def rrCritical (a : ℝ) : ℝ := ∑' i : D.Root, D.rrLine a i

def rrDefect (a : ℝ) : ℝ := D.rrFull a - D.rrCritical a

theorem rr_split (a : ℝ) (i : D.Root) :
    D.rrPole a i = D.rrOff a i + D.rrLine a i := by
  by_cases h : i.val.re = 0
  · simp [rrPole, rrOff, rrLine, h]
  · simp [rrOff, rrLine, h]

theorem rr_off_nonneg (a : ℝ) (ha : 1/2 < a) (i : D.Root) : 0 ≤ D.rrOff a i := by
  unfold rrOff
  split
  · exact le_rfl
  · exact (D.rr_pos a ha i).le

theorem rr_line_nonneg (a : ℝ) (ha : 1/2 < a) (i : D.Root) : 0 ≤ D.rrLine a i := by
  have hp := (D.rr_pos a ha i).le
  by_cases h : i.val.re = 0
  · rw [D.rr_split, show D.rrOff a i = 0 by simp [rrOff, h], zero_add] at hp
    exact hp
  · simp [rrLine, h]

theorem rr_line_summable (a : ℝ) (ha : 1/2 < a)
    (hs : HasSum (D.rrPole a) (D.rrFull a)) : Summable (D.rrLine a) := by
  refine Summable.of_nonneg_of_le (D.rr_line_nonneg a ha) (fun i => ?_) hs.summable
  rw [D.rr_split]
  exact le_add_of_nonneg_left (D.rr_off_nonneg a ha i)

theorem rr_off_hasSum (a : ℝ) (ha : 1/2 < a)
    (hs : HasSum (D.rrPole a) (D.rrFull a)) : HasSum (D.rrOff a) (D.rrDefect a) := by
  have hc : HasSum (D.rrLine a) (D.rrCritical a) := (D.rr_line_summable a ha hs).hasSum
  unfold rrDefect
  refine (hs.sub hc).congr_fun (fun i => ?_)
  rw [D.rr_split, add_sub_cancel_right]

/-- Every off-line root gives an explicit positive lower bound for the defect. -/
theorem rr_witness (a : ℝ) (ha : 1/2 < a) (hs : HasSum (D.rrPole a) (D.rrFull a))
    (i : D.Root) (hi : i.val.re ≠ 0) :
    0 < D.rrPole a i ∧ D.rrPole a i ≤ D.rrDefect a := by
  have ho := D.rr_off_hasSum a ha hs
  have hb := ho.summable.le_tsum i (fun j _ => D.rr_off_nonneg a ha j)
  rw [ho.tsum_eq, show D.rrOff a i = D.rrPole a i by simp [rrOff, hi]] at hb
  exact ⟨D.rr_pos a ha i, hb⟩

theorem rr_zero_iff (a : ℝ) (ha : 1/2 < a) (hs : HasSum (D.rrPole a) (D.rrFull a)) :
    D.rrDefect a = 0 ↔ ∀ i : D.Root, i.val.re = 0 := by
  constructor
  · intro h i
    by_contra hi
    obtain ⟨hp, hb⟩ := D.rr_witness a ha hs i hi
    exact (lt_irrefl (0 : ℝ)) ((hp.trans_le hb).trans_eq h)
  · intro h
    rw [← (D.rr_off_hasSum a ha hs).tsum_eq]
    simp [rrOff, h]

theorem rr_marks_iff :
    (∀ s : ℂ, Z s → s.re = (1:ℝ)/2) ↔ ∀ i : D.Root, i.val.re = 0 := by
  constructor
  · intro h i
    have hz : Z (uncenter i.val) := (D.marks _).mpr (by
      rw [center_uncenter]
      exact i.property)
    have he : i.val.re + 1/2 = 1/2 := h _ hz
    linarith only [he]
  · intro h s hs
    have he : s.re - 1/2 = 0 := h ⟨PoissonLelong.center s, (D.marks s).mp hs⟩
    exact sub_eq_zero.mp he

end Completion

namespace Completed

variable {Z : ℂ → Prop} (A : Completed Z)

/-- The uncentered evaluation point is in the Euler half-plane. -/
theorem rr_right (a : ℝ) (ha : 1/2 < a) : 1 < ((1/2 : ℂ) + (a : ℂ)).re := by
  norm_num
  <;> linarith

theorem rr_full_eq (a : ℝ) :
    A.completion.rrFull a =
      (deriv A.value (1/2 + (a : ℂ)) / A.value (1/2 + (a : ℂ))).re := by
  change (deriv A.centered (a : ℂ) / A.centered (a : ℂ)).re = _
  rw [A.centered_slope]

/-- The arithmetic reading uses the actual factor and absolutely convergent
prime-power series. It does not involve a zero sum. -/
theorem rr_prime_eq (a : ℝ) (ha : 1/2 < a) :
    A.completion.rrFull a =
      (deriv A.factor (1/2 + (a : ℂ)) / A.factor (1/2 + (a : ℂ)) -
        LSeries (LSeries.logMul A.coeff) (1/2 + (a : ℂ))).re := by
  rw [A.rr_full_eq, A.product_slope (rr_right a ha)]

/-- One fixed shift for any completed Euler product with the indicated order bound. -/
theorem rr_iff (h : A.OrderBound) (a : ℝ) (ha : 1/2 < a) :
    (∀ s : ℂ, Z s → s.re = (1:ℝ)/2) ↔ A.completion.rrDefect a = 0 :=
  A.completion.rr_marks_iff.trans
    (A.completion.rr_zero_iff a ha (A.rr_expansion h a ha)).symm

end Completed

end Secondgen.Admission.OddURH.GrandReadout
end
