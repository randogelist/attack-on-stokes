import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.supplication_02.FirstDigitTail_uncompiled
import Frontdoor.AlphabetEdge
import Frontdoor.CubicGrowthEdge

/-! AX06 supplication 03: one relation-dependent cutoff and strict
quantitative first-digit separation. Prepared source only. -/

noncomputable section
open Filter
open scoped BigOperators Topology
namespace NumberTheory.FrontdoorSpecialisation2

/-- AX03 and AX05 produce a common cutoff, independent of both codes
and the affine target. The lower bound is retained quantitatively. -/
theorem ax06_late_digit_bounds {b : ℕ} {σ : ℝ}
    (hb : 2 ≤ b) (hs : 0 < σ) (ht : σ < 1)
    (h03 : DirichletShiftLeadingCoefficient)
    (h04 : AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY)
    (h05 : AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE)
    (g : DirichletLIndex →₀ ℂ) (hg : g ≠ 0) :
    ∃ N J : ℕ, 1 ≤ N ∧ relationCoefficient g N ≠ 0 ∧
      ∀ (c d : FrontdoorCode b σ) (j : ℕ), J ≤ j →
        c.1 j ≠ d.1 j →
        (‖relationCoefficient g N‖ /
          (2 * (NumberTheory.Frontdoor.denom b (j + 1) : ℝ) *
            (N : ℝ) ^ (2 * (j + 1))) ≤ ‖ax06DifferenceTerm g c d j‖) ∧
        (‖ax06DifferenceTail g c d j‖ ≤ ‖relationCoefficient g N‖ /
          (4 * (NumberTheory.Frontdoor.denom b (j + 1) : ℝ) *
            (N : ℝ) ^ (2 * (j + 1)))) := by
  classical
  obtain ⟨N, hN, ha, _, _, R, hR⟩ := h03 g hg
  have ha0 : 0 < ‖relationCoefficient g N‖ := norm_pos_iff.mpr ha
  have hlim : Tendsto (fun j : ℕ =>
      (2 * relationBound g) * ((N : ℝ) ^ (2 * (j + 1)) /
        (NumberTheory.Frontdoor.weight b σ (j + 1) : ℝ))) atTop (nhds (0 : ℝ)) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := 2 * relationBound g)).mul (h05.domination b σ hb hs ht N hN)
  have hev := hlim.eventually_lt_const (show 0 < ‖relationCoefficient g N‖ / 4 by positivity)
  obtain ⟨J0, hJ0⟩ := eventually_atTop.1 hev
  refine ⟨N, max R J0, hN, ha, ?_⟩
  intro c d j hj hne
  let q : ℝ := (NumberTheory.Frontdoor.denom b (j + 1) : ℝ)
  let w : ℝ := (NumberTheory.Frontdoor.weight b σ (j + 1) : ℝ)
  let p : ℝ := (N : ℝ) ^ (2 * (j + 1))
  let a : ℝ := ‖relationCoefficient g N‖
  let B : ℝ := relationBound g
  have hq : 0 < q := NumberTheory.Frontdoor.denom_cast_positive b (j + 1)
  have hw : 0 < w := by
    dsimp [w]
    exact_mod_cast NumberTheory.Frontdoor.weight_pos_of_cutoff b σ (j + 1)
      (NumberTheory.Frontdoor.cubic_cutoff b hb (j + 1))
  have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hp : 0 < p := pow_pos hNp _
  have ha' : 0 < a := ha0
  have hRj : R ≤ j + 1 :=
    le_trans (le_trans (le_max_left R J0) hj) (Nat.le_succ j)
  have hJj : J0 ≤ j := le_trans (le_max_right _ _) hj
  have hlead : a / (2 * p) ≤ ‖relationShift g (j + 1)‖ := hR _ hRj
  have hsmall : (2 * B) * (p / w) < a / 4 := hJ0 j hJj
  have hcross : (2 * B) * p < (a / 4) * w := by
    rw [← mul_div_assoc] at hsmall
    exact (div_lt_iff₀ hw).1 hsmall
  have htailbound : 2 * B / (q * w) ≤ a / (4 * q * p) := by
    apply (div_le_div_iff₀ (mul_pos hq hw) (by positivity : 0 < 4 * q * p)).2
    calc
      (2 * B) * (4 * q * p) = ((2 * B) * p) * (4 * q) := by ring
      _ ≤ ((a / 4) * w) * (4 * q) :=
        mul_le_mul_of_nonneg_right hcross.le (show 0 ≤ 4 * q by positivity)
      _ = a * (q * w) := by ring
  have hfirst : a / (2 * q * p) ≤ ‖ax06DifferenceTerm g c d j‖ := by
    rw [ax06_differenceTerm_norm]
    change a / (2 * q * p) ≤ |ax06SignedDigit c d j| / q * ‖relationShift g (j + 1)‖
    calc
      _ = (1 / q) * (a / (2 * p)) := by
        field_simp [hq.ne', hp.ne'] <;> ring
      _ ≤ _ := mul_le_mul
        (div_le_div_of_nonneg_right (ax06_signedDigit_abs_ge_one c d j hne) hq.le)
        hlead (by positivity) (div_nonneg (abs_nonneg _) hq.le)
  have htail : ‖ax06DifferenceTail g c d j‖ ≤ a / (4 * q * p) :=
    (ax06_differenceTail_norm_le hb hs ht h04 h05 g c d j).trans htailbound
  exact ⟨hfirst, htail⟩

/-- The quantitative separation is recovered from the reusable signed
leading-term and tail bounds and the exact affine difference identity. -/
theorem ax06_late_digit_separation {b : ℕ} {σ : ℝ}
    (hb : 2 ≤ b) (hs : 0 < σ) (ht : σ < 1)
    (h03 : DirichletShiftLeadingCoefficient)
    (h04 : AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY)
    (h05 : AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE)
    (g : DirichletLIndex →₀ ℂ) (hg : g ≠ 0) :
    ∃ N J : ℕ, 1 ≤ N ∧ relationCoefficient g N ≠ 0 ∧
      ∀ (c d : FrontdoorCode b σ) (j : ℕ), J ≤ j →
        c.1 j ≠ d.1 j → (∀ n : ℕ, n < j → c.1 n = d.1 n) →
        ‖relationCoefficient g N‖ /
          (4 * (NumberTheory.Frontdoor.denom b (j + 1) : ℝ) *
            (N : ℝ) ^ (2 * (j + 1))) ≤
          ‖dirichletAffineValue b σ g d - dirichletAffineValue b σ g c‖ := by
  obtain ⟨N, J, hN, ha, hbounds⟩ := ax06_late_digit_bounds hb hs ht h03 h04 h05 g hg
  refine ⟨N, J, hN, ha, ?_⟩
  intro c d j hj hne hpre
  let q : ℝ := (NumberTheory.Frontdoor.denom b (j + 1) : ℝ)
  let p : ℝ := (N : ℝ) ^ (2 * (j + 1))
  let a : ℝ := ‖relationCoefficient g N‖
  have hq : 0 < q := NumberTheory.Frontdoor.denom_cast_positive b (j + 1)
  have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hp : 0 < p := pow_pos hNp _
  obtain ⟨hfirst, htail⟩ := hbounds c d j hj hne
  change a / (2 * q * p) ≤ ‖ax06DifferenceTerm g c d j‖ at hfirst
  change ‖ax06DifferenceTail g c d j‖ ≤ a / (4 * q * p) at htail
  have hrev : ‖ax06DifferenceTerm g c d j‖ - ‖ax06DifferenceTail g c d j‖ ≤
      ‖ax06DifferenceTerm g c d j + ax06DifferenceTail g c d j‖ := by
    simpa only [norm_neg, sub_neg_eq_add] using
      norm_sub_norm_le (ax06DifferenceTerm g c d j) (-ax06DifferenceTail g c d j)
  rw [ax06_affine_difference_split hb hs ht h04 h05 g c d j hpre]
  change a / (4 * q * p) ≤ ‖ax06DifferenceTerm g c d j + ax06DifferenceTail g c d j‖
  have hhalf : a / (2 * q * p) = 2 * (a / (4 * q * p)) := by
    field_simp [hq.ne', hp.ne'] <;> ring
  linarith only [hfirst, htail, hrev, hhalf]

end NumberTheory.FrontdoorSpecialisation2
