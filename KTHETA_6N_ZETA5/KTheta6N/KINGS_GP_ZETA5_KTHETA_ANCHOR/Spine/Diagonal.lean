import KTheta6N.KINGS_GP_ZETA5_KTHETA_ANCHOR.Spine.Schedule
import KTheta6N.KINGS_GP_ZETA5_KTHETA_ANCHOR.Spine.Parity
import KTheta6N.KINGS_GP_ZETA5_KTHETA_ANCHOR.Spine.Transport

/-! BX32. Both diagonal entries of the rational affine identity, including
the prescribed cap and a single h on all successful indices. -/

namespace KThetaAnchor.Diagonal
open Filter Anchor Transport
noncomputable section

def factor (l u c d a b : ℚ) : Prop :=
  ∃ s t : ℚ, 0 < s ∧ 0 < t ∧
    ∀ x : ℚ, x*a+b = c*(x-l)*s + d*(u-x)*t

/-- Pair the two positive coefficients of each form along the diagonal. -/
def certificate {B : ℤ} (F : Pair B) (h : ℕ) (l u c d : ℚ) : Prop :=
  let v := (1/3 + 1/(h : ℚ)) / (B : ℚ)
  factor l u c d F.b (-(F.a : ℚ)-v) ∧ factor l u c d (-(F.d : ℚ)) (F.c-v)

theorem identity_iff {B : ℤ} (F : Pair B) (h : ℕ) {l u c d : ℚ}
    (hu : l < u) (hc : 0 < c) (hd : 0 < d) :
    test F h l u ↔ certificate F h l u c d := by
  have hB : 0 < (B : ℚ) := by
    exact_mod_cast ((show (0 : ℤ) < 1 by decide).trans_le (F.hb.trans F.hbB))
  have hb : (0 : ℚ) < F.b := by
    exact_mod_cast ((show (0 : ℤ) < 1 by decide).trans_le F.hb)
  have he : (0 : ℚ) < F.d := by
    exact_mod_cast ((show (0 : ℤ) < 1 by decide).trans_le F.hd)
  unfold test
  rw [mul_comm (B : ℚ), mul_comm (B : ℚ), ← div_lt_iff₀ hB, ← div_lt_iff₀ hB]
  simp only [certificate, factor, ← positive_factors_iff hu hc hd]
  constructor
  · rintro ⟨hl,hr⟩
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · linarith only [hl]
    · linarith only [hl, mul_lt_mul_of_pos_right hu hb]
    · linarith only [hr, mul_lt_mul_of_pos_right hu he]
    · linarith only [hr]
  · rintro ⟨⟨hl,_⟩,⟨_,hr⟩⟩
    constructor
    · linarith only [hl]
    · linarith only [hr]

/-- Every identity is over the rationals. The orders, slopes, and zeros
can change with j, while the integer h cannot. -/
def cofinal (l u c d : ℕ → ℚ) : Prop :=
  ∃ h : ℕ, 7 ≤ h ∧ ∀ J : ℕ, ∃ j ≥ J, ∃ F : Pair (cap j),
    certificate F h (l j) (u j) (c j) (d j)

theorem BX32_diagonal {x : ℝ} {l u c d : ℕ → ℚ}
    (hr : Readout x l u)
    (hs : ∀ᶠ j in atTop, l j < u j ∧ 0 < c j ∧ 0 < d j) :
    H3 x ↔ cofinal l u c d := by
  rw [BX32 hr]
  obtain ⟨N,hN⟩ := eventually_atTop.1 hs
  constructor
  · rintro ⟨h,hh,hF⟩
    refine ⟨h,hh,?_⟩
    intro J
    obtain ⟨j,hj,F,hjF⟩ := hF (max J N)
    obtain ⟨hu,hc,hd⟩ := hN j ((le_max_right _ _).trans hj)
    exact ⟨j,(le_max_left _ _).trans hj,F,(identity_iff F h hu hc hd).mp hjF⟩
  · rintro ⟨h,hh,hF⟩
    refine ⟨h,hh,?_⟩
    intro J
    obtain ⟨j,hj,F,hjF⟩ := hF (max J N)
    obtain ⟨hu,hc,hd⟩ := hN j ((le_max_right _ _).trans hj)
    exact ⟨j,(le_max_left _ _).trans hj,F,(identity_iff F h hu hc hd).mpr hjF⟩

/-- Nesting of the determinant brackets along the scheduled orders.
No monotonicity of the rational enclosures is assumed or inferred. -/
theorem scheduled_nesting {r : ℝ} {f g : ℕ → ℝ} (x : ℝ) (h : Parity.Ratios f g r) :
    ∀ᶠ j in atTop,
      Parity.bracket x f g (Schedule.order (j+1)) ⊆ Parity.bracket x f g (Schedule.order j) := by
  filter_upwards [Schedule.order_tendsto.eventually (Parity.even_nesting x h)] with j hj
  rcases Schedule.order_step j with he | he
  · intro y hy
    rw [he] at hy
    exact hy
  · rw [he]
    intro y hy
    exact hj 1 (by decide) (show y ∈ Parity.closedBracket x f g (Schedule.order j+2) from
      ⟨hy.1.le, hy.2.le⟩)

end
end KThetaAnchor.Diagonal
