import OddZetaConditional.UniformAdjacentAdmission

/-!
# Exact cross-numerator and scalar-score forms of adjacent admission

PREPARED_SOURCE: static inspection only; this module has not been executed.
The scalar score is defined by a rational formula. No matrix realization,
Hilbert-space construction, or supremum theorem is asserted in this file.
ScoreSaturation uses the exact thresholds B / (B + 1), for every B >= 1.
All analytic providers remain ordinary hypotheses. No research axiom or
omitted proof is introduced.
-/

set_option autoImplicit false

noncomputable section

namespace AttackOnZeta.UniformAdjacentSaturation

open UniformAdjacentAdmission

/-- Advanced reduced denominator multiplied by the exact adjacent gap. -/
def cost (r : ℕ → ℕ → ℚ) (J m : ℕ) : ℚ :=
  ((r (J + 1) m).den : ℚ) * adjacentGap r J m

/-- Rational scalar score associated with the adjacent arithmetic cost. -/
def score (r : ℕ → ℕ → ℚ) (J m : ℕ) : ℚ :=
  1 / (1 + cost r J m)

/-- Integer cross-numerator of the two reduced rational roots. -/
def crossNumerator (r : ℕ → ℕ → ℚ) (J m : ℕ) : ℤ :=
  (r (J + 1) m).num * ((r J m).den : ℤ) -
    (r J m).num * ((r (J + 1) m).den : ℤ)

theorem crossNumerator_cast_identity (r : ℕ → ℕ → ℚ) (J m : ℕ) :
    (crossNumerator r J m : ℚ) = ((r J m).den : ℚ) * cost r J m := by
  have hR : (crossNumerator r J m : ℝ) =
      ((r J m).den : ℝ) * (cost r J m : ℝ) := by
    calc
      (crossNumerator r J m : ℝ) =
          ((r (J + 1) m).den : ℝ) * ((r J m).den : ℝ) *
            ((r (J + 1) m : ℝ) - (r J m : ℝ)) :=
        PositiveRationalApproximation.rational_gap_integer_identity
          (r (J + 1) m) (r J m)
      _ = ((r J m).den : ℝ) * (cost r J m : ℝ) := by
        simp only [cost, adjacentGap, Rat.cast_mul, Rat.cast_sub, Rat.cast_natCast]
        ring
  exact_mod_cast hR

theorem cost_pos
    (alpha : ℝ) (r : ℕ → ℕ → ℚ)
    (hpos : PositiveErrors alpha r) (hhalf : HalfContraction alpha r)
    (J m : ℕ) : 0 < cost r J m := by
  have hb := adjacent_next_error_bounds alpha r hpos hhalf J m
  have hgapR : (0 : ℝ) < (adjacentGap r J m : ℝ) := hb.1.trans_le hb.2
  have hgap : (0 : ℚ) < adjacentGap r J m := by exact_mod_cast hgapR
  have hd : (0 : ℚ) < ((r (J + 1) m).den : ℚ) := by
    exact_mod_cast (r (J + 1) m).den_pos
  exact mul_pos hd hgap

theorem crossNumerator_pos
    (alpha : ℝ) (r : ℕ → ℕ → ℚ)
    (hpos : PositiveErrors alpha r) (hhalf : HalfContraction alpha r)
    (J m : ℕ) : 0 < crossNumerator r J m := by
  have hd : (0 : ℚ) < ((r J m).den : ℚ) := by
    exact_mod_cast (r J m).den_pos
  have hc : (0 : ℚ) < (crossNumerator r J m : ℚ) := by
    rw [crossNumerator_cast_identity]
    exact mul_pos hd (cost_pos alpha r hpos hhalf J m)
  exact_mod_cast hc

def CrossCheck (r : ℕ → ℕ → ℚ) (B J m : ℕ) : Prop :=
  (B : ℤ) * crossNumerator r J m < ((r J m).den : ℤ)

instance (r : ℕ → ℕ → ℚ) (B J m : ℕ) :
    Decidable (CrossCheck r B J m) := by
  unfold CrossCheck
  infer_instance

theorem crossCheck_iff_rat (r : ℕ → ℕ → ℚ) (B J m : ℕ) :
    CrossCheck r B J m ↔
      (B : ℚ) * (crossNumerator r J m : ℚ) < ((r J m).den : ℚ) := by
  unfold CrossCheck
  constructor <;> intro h <;> exact_mod_cast h

theorem adjacentCheck_iff_cost (r : ℕ → ℕ → ℚ) (B J m : ℕ) :
    AdjacentCheck r B J m ↔ (B : ℚ) * cost r J m < 1 := by
  simp only [AdjacentCheck, cost, mul_assoc]

/-- Exact integer reformulation; no positivity assumption on the gap is
needed for the algebraic equivalence. Reduced denominators are positive. -/
theorem adjacentCheck_iff_crossCheck (r : ℕ → ℕ → ℚ) (B J m : ℕ) :
    AdjacentCheck r B J m ↔ CrossCheck r B J m := by
  rw [adjacentCheck_iff_cost, crossCheck_iff_rat]
  have hd : (0 : ℚ) < ((r J m).den : ℚ) := by
    exact_mod_cast (r J m).den_pos
  have he :
      (B : ℚ) * (crossNumerator r J m : ℚ) =
        ((r J m).den : ℚ) * ((B : ℚ) * cost r J m) := by
    rw [crossNumerator_cast_identity]
    ring
  rw [he]
  constructor
  · intro h
    simpa only [mul_one] using mul_lt_mul_of_pos_left h hd
  · intro h
    by_contra hn
    have hge : 1 ≤ (B : ℚ) * cost r J m := le_of_not_gt hn
    have hmul := mul_le_mul_of_nonneg_left hge hd.le
    have hfloor : ((r J m).den : ℚ) ≤
        ((r J m).den : ℚ) * ((B : ℚ) * cost r J m) := by
      simpa only [mul_one] using hmul
    exact (not_lt_of_ge hfloor) h

/-- Elementary reciprocal transformation at the exact rational threshold. -/
theorem cost_lt_one_iff_score_threshold
    (gamma : ℚ) (hgamma : 0 ≤ gamma) (B : ℕ) :
    (B : ℚ) * gamma < 1 ↔
      (B : ℚ) / ((B : ℚ) + 1) < 1 / (1 + gamma) := by
  have hBden : (0 : ℚ) < (B : ℚ) + 1 := by positivity
  have hgden : (0 : ℚ) < 1 + gamma := by linarith only [hgamma]
  rw [div_lt_div_iff₀ hBden hgden]
  constructor <;> intro h <;> nlinarith only [h]

def ScoreCheck (r : ℕ → ℕ → ℚ) (B J m : ℕ) : Prop :=
  (B : ℚ) / ((B : ℚ) + 1) < score r J m

instance (r : ℕ → ℕ → ℚ) (B J m : ℕ) :
    Decidable (ScoreCheck r B J m) := by
  unfold ScoreCheck
  infer_instance

theorem adjacentCheck_iff_scoreCheck
    (r : ℕ → ℕ → ℚ) (B J m : ℕ) (hcost : 0 ≤ cost r J m) :
    AdjacentCheck r B J m ↔ ScoreCheck r B J m := by
  rw [adjacentCheck_iff_cost]
  exact cost_lt_one_iff_score_threshold (cost r J m) hcost B

theorem score_bounds
    (r : ℕ → ℕ → ℚ) (J m : ℕ) (hcost : 0 < cost r J m) :
    0 < score r J m ∧ score r J m < 1 := by
  have hd : (0 : ℚ) < 1 + cost r J m := by linarith only [hcost]
  constructor
  · exact one_div_pos.mpr hd
  · change 1 / (1 + cost r J m) < (1 : ℚ)
    rw [div_lt_iff₀ hd]
    linarith only [hcost]

def CrossAdmission (r : ℕ → ℕ → ℚ) : Prop :=
  ∀ B : ℕ, 1 ≤ B → ∃ J m : ℕ, CrossCheck r B J m

def ScoreSaturation (r : ℕ → ℕ → ℚ) : Prop :=
  ∀ B : ℕ, 1 ≤ B → ∃ J m : ℕ, ScoreCheck r B J m

theorem ADJACENT_ADMISSION_IFF_CROSS_ADMISSION (r : ℕ → ℕ → ℚ) :
    AdjacentAdmission r ↔ CrossAdmission r := by
  constructor
  · intro h B hB
    obtain ⟨J, m, hc⟩ := h B hB
    exact ⟨J, m, (adjacentCheck_iff_crossCheck r B J m).mp hc⟩
  · intro h B hB
    obtain ⟨J, m, hc⟩ := h B hB
    exact ⟨J, m, (adjacentCheck_iff_crossCheck r B J m).mpr hc⟩

theorem ADJACENT_ADMISSION_IFF_SCORE_SATURATION
    (r : ℕ → ℕ → ℚ) (hcost : ∀ J m : ℕ, 0 ≤ cost r J m) :
    AdjacentAdmission r ↔ ScoreSaturation r := by
  constructor
  · intro h B hB
    obtain ⟨J, m, hc⟩ := h B hB
    exact ⟨J, m, (adjacentCheck_iff_scoreCheck r B J m (hcost J m)).mp hc⟩
  · intro h B hB
    obtain ⟨J, m, hc⟩ := h B hB
    exact ⟨J, m, (adjacentCheck_iff_scoreCheck r B J m (hcost J m)).mpr hc⟩

theorem irrational_of_score_saturation
    (alpha : ℝ) (r : ℕ → ℕ → ℚ)
    (hpos : PositiveErrors alpha r) (hhalf : HalfContraction alpha r)
    (hscore : ScoreSaturation r) : Irrational alpha :=
  irrational_of_adjacent_admission alpha r hpos hhalf
    ((ADJACENT_ADMISSION_IFF_SCORE_SATURATION r
      (fun J m => (cost_pos alpha r hpos hhalf J m).le)).mpr hscore)

/-- Uniform family receiver for the actual odd zeta values. Saturation
must be supplied separately for every weight k >= 1. -/
theorem ALL_ODD_ZETA_IRRATIONAL_OF_UNIFORM_SCORE_SATURATION
    (r : ℕ → ℕ → ℕ → ℚ)
    (hpos : ∀ k : ℕ, 1 ≤ k → PositiveErrors (oddZeta k) (r k))
    (hhalf : ∀ k : ℕ, 1 ≤ k → HalfContraction (oddZeta k) (r k))
    (hscore : ∀ k : ℕ, 1 ≤ k → ScoreSaturation (r k)) :
    ∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k) := by
  intro k hk
  exact irrational_of_score_saturation
    (oddZeta k) (r k) (hpos k hk) (hhalf k hk) (hscore k hk)

end AttackOnZeta.UniformAdjacentSaturation
