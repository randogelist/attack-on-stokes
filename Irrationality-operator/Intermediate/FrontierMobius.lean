import Intermediate.Edge01
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Candidate arithmetic transport for the number frontier.
An integer matrix transports exact integer residuals. The sign of its
residual multiplier is handled explicitly, since SmallIntegerForms permits
signed integer coefficients. This source has not been compiled locally. -/

namespace IrrationalityOperator.Intermediate

noncomputable def frontierMobius (a b c d : ℤ) (x : ℝ) : ℝ :=
  ((a : ℝ) * x + (b : ℝ)) / ((c : ℝ) * x + (d : ℝ))

/-- Exact transport of an integer linear form, without any denominator
positivity requirement on either integer coefficient q or c*p+d*q. -/
theorem FM_residual_identity (a b c d p q : ℤ) (x : ℝ)
    (hden : (c : ℝ) * x + (d : ℝ) ≠ 0) :
    ((c * p + d * q : ℤ) : ℝ) * frontierMobius a b c d x -
        ((a * p + b * q : ℤ) : ℝ) =
      (((a * d - b * c : ℤ) : ℝ) / ((c : ℝ) * x + (d : ℝ))) *
        ((q : ℝ) * x - (p : ℝ)) := by
  unfold frontierMobius
  simp only [Int.cast_add, Int.cast_mul, Int.cast_sub]
  field_simp [hden]
  <;> ring

/-- A nondegenerate integer matrix has no pole at a value with small
integer forms: a pole would express that value as a rational number. -/
theorem FM_denominator_ne_zero (a b c d : ℤ) (x : ℝ)
    (hx : SmallIntegerForms x) (hdet : a * d - b * c ≠ 0) :
    (c : ℝ) * x + (d : ℝ) ≠ 0 := by
  intro hz
  by_cases hc : c = 0
  · have hdR : (d : ℝ) = 0 := by simpa [hc] using hz
    have hd : d = 0 := by exact_mod_cast hdR
    exact hdet (by simp [hc, hd])
  · have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc
    have hxeq : x = ((-d : ℤ) : ℝ) / (c : ℝ) := by
      apply (eq_div_iff_mul_eq hcR).2
      simp only [Int.cast_neg]
      calc
        x * (c : ℝ) = (c : ℝ) * x := mul_comm _ _
        _ = -(d : ℝ) := by linarith
    have hirr : Irrational x := E01_integer_form_soundness x hx
    have hne := (irrational_iff_ne_rational x).mp hirr (-d) c hc
    exact hne hxeq

/-- Small positive integer forms survive every nondegenerate integer
Mobius transformation. If the multiplier is negative, negate both
transported integer coefficients to restore a positive residual. -/
theorem FM_small_integer_forms (a b c d : ℤ) (x : ℝ)
    (hx : SmallIntegerForms x) (hdet : a * d - b * c ≠ 0)
    (hden : (c : ℝ) * x + (d : ℝ) ≠ 0) :
    SmallIntegerForms (frontierMobius a b c d x) := by
  let k : ℝ :=
    ((a * d - b * c : ℤ) : ℝ) / ((c : ℝ) * x + (d : ℝ))
  have hdetR : ((a * d - b * c : ℤ) : ℝ) ≠ 0 := by
    exact_mod_cast hdet
  have hk : k ≠ 0 := div_ne_zero hdetR hden
  intro ε hε
  rcases lt_trichotomy k 0 with hkneg | hkeq | hkpos
  · have hneg : 0 < -k := neg_pos.mpr hkneg
    obtain ⟨p, q, hp, hs⟩ := hx (ε / (-k)) (div_pos hε hneg)
    have hres :
        ((c * p + d * q : ℤ) : ℝ) * frontierMobius a b c d x -
            ((a * p + b * q : ℤ) : ℝ) =
          k * ((q : ℝ) * x - (p : ℝ)) :=
      FM_residual_identity a b c d p q x hden
    have hresNeg :
        ((-(c * p + d * q) : ℤ) : ℝ) * frontierMobius a b c d x -
            ((-(a * p + b * q) : ℤ) : ℝ) =
          (-k) * ((q : ℝ) * x - (p : ℝ)) := by
      calc
        _ = -(((c * p + d * q : ℤ) : ℝ) * frontierMobius a b c d x -
            ((a * p + b * q : ℤ) : ℝ)) := by
              simp only [Int.cast_neg]
              ring
        _ = -(k * ((q : ℝ) * x - (p : ℝ))) := by rw [hres]
        _ = (-k) * ((q : ℝ) * x - (p : ℝ)) := by ring
    refine ⟨-(a * p + b * q), -(c * p + d * q), ?_, ?_⟩
    · rw [hresNeg]
      exact mul_pos hneg hp
    · rw [hresNeg]
      simpa only [mul_comm] using (lt_div_iff₀ hneg).mp hs
  · exact (hk hkeq).elim
  · obtain ⟨p, q, hp, hs⟩ := hx (ε / k) (div_pos hε hkpos)
    have hres :
        ((c * p + d * q : ℤ) : ℝ) * frontierMobius a b c d x -
            ((a * p + b * q : ℤ) : ℝ) =
          k * ((q : ℝ) * x - (p : ℝ)) :=
      FM_residual_identity a b c d p q x hden
    refine ⟨a * p + b * q, c * p + d * q, ?_, ?_⟩
    · rw [hres]
      exact mul_pos hkpos hp
    · rw [hres]
      simpa only [mul_comm] using (lt_div_iff₀ hkpos).mp hs

theorem FM_irrational (a b c d : ℤ) (x : ℝ)
    (hx : SmallIntegerForms x) (hdet : a * d - b * c ≠ 0)
    (hden : (c : ℝ) * x + (d : ℝ) ≠ 0) :
    Irrational (frontierMobius a b c d x) := by
  exact E01_integer_form_soundness _
    (FM_small_integer_forms a b c d x hx hdet hden)

/-- The pole exclusion is supplied by the existing arithmetic soundness
theorem, so only matrix nondegeneracy remains as an extra hypothesis. -/
theorem FM_small_integer_forms_of_det (a b c d : ℤ) (x : ℝ)
    (hx : SmallIntegerForms x) (hdet : a * d - b * c ≠ 0) :
    SmallIntegerForms (frontierMobius a b c d x) := by
  exact FM_small_integer_forms a b c d x hx hdet
    (FM_denominator_ne_zero a b c d x hx hdet)

theorem FM_irrational_of_det (a b c d : ℤ) (x : ℝ)
    (hx : SmallIntegerForms x) (hdet : a * d - b * c ≠ 0) :
    Irrational (frontierMobius a b c d x) := by
  exact E01_integer_form_soundness _
    (FM_small_integer_forms_of_det a b c d x hx hdet)

/-- The HVR affine map has matrix [1,12;0,16]. Its integer residual
is exactly the original residual, with no change in its bound. -/
theorem FM_hvr_affine_residual (x : ℝ) (p q : ℤ) :
    ((16 * q : ℤ) : ℝ) * ((3 : ℝ) / 4 + x / 16) -
        ((12 * q + p : ℤ) : ℝ) =
      (q : ℝ) * x - (p : ℝ) := by
  norm_num [Int.cast_mul, Int.cast_add]
  <;> ring

theorem FM_hvr_affine_small_integer_forms (x : ℝ)
    (hx : SmallIntegerForms x) :
    SmallIntegerForms ((3 : ℝ) / 4 + x / 16) := by
  intro ε hε
  obtain ⟨p, q, hp, hs⟩ := hx ε hε
  refine ⟨12 * q + p, 16 * q, ?_, ?_⟩
  · rw [FM_hvr_affine_residual]
    exact hp
  · rw [FM_hvr_affine_residual]
    exact hs

theorem FM_hvr_affine_irrational (x : ℝ) (hx : SmallIntegerForms x) :
    Irrational ((3 : ℝ) / 4 + x / 16) := by
  exact E01_integer_form_soundness _ (FM_hvr_affine_small_integer_forms x hx)

/-- Exact identity for x/(1+t*x), with an integer rank-one parameter. -/
theorem FM_rank_one_residual (t p q : ℤ) (x : ℝ)
    (hden : 1 + (t : ℝ) * x ≠ 0) :
    ((q + t * p : ℤ) : ℝ) * (x / (1 + (t : ℝ) * x)) - (p : ℝ) =
      ((q : ℝ) * x - (p : ℝ)) / (1 + (t : ℝ) * x) := by
  simp only [Int.cast_add, Int.cast_mul]
  field_simp [hden]
  <;> ring

theorem FM_rank_one_positive_witness (t p q : ℤ) (x ε : ℝ)
    (hden : 0 < 1 + (t : ℝ) * x)
    (hpos : 0 < (q : ℝ) * x - (p : ℝ))
    (hbound : (q : ℝ) * x - (p : ℝ) ≤ ε) :
    0 < ((q + t * p : ℤ) : ℝ) * (x / (1 + (t : ℝ) * x)) - (p : ℝ) ∧
      ((q + t * p : ℤ) : ℝ) * (x / (1 + (t : ℝ) * x)) - (p : ℝ) ≤
        ε / (1 + (t : ℝ) * x) := by
  have hres := FM_rank_one_residual t p q x (ne_of_gt hden)
  constructor
  · rw [hres]
    exact div_pos hpos hden
  · rw [hres]
    apply (div_le_div_iff₀ hden hden).2
    exact mul_le_mul_of_nonneg_right hbound hden.le

end IrrationalityOperator.Intermediate
