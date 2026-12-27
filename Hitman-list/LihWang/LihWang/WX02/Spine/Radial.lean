import LihWang.WX02.Spine.Transfer
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! §41. Derive the midpoint reduction from a polynomial inequality.
All derivative expressions use the finite coefficients in LihWang.Spine.Expansion. -/

noncomputable section
namespace LihWang.WX02

variable {n m : ℕ}

def slopePoly (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 4), coeff A k * ((k : ℝ) * t ^ (k - 1))

theorem hasDerivAt_line (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (line A) (slopePoly A t) t := by
  have he : line A = fun x : ℝ =>
      ∑ k ∈ Finset.range (n + 4), coeff A k * x ^ k :=
    funext (line_eq_sum A)
  rw [he]
  exact HasDerivAt.fun_sum (u := Finset.range (n + 4))
    (A := fun (k : ℕ) (x : ℝ) => coeff A k * x ^ k)
    (A' := fun k => coeff A k * ((k : ℝ) * t ^ (k - 1)))
    (fun k _ => (hasDerivAt_pow k t).const_mul (coeff A k))

def radial (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : ℝ :=
  (line A t - d n) / t

def drift (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : ℝ :=
  slopePoly A t * t - (line A t - d n)

def DriftSign (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → x ≤ 1 / 2 → 0 ≤ drift A x

theorem hasDerivAt_radial (A : Matrix (Fin n) (Fin n) ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (radial A) (drift A x / x ^ 2) x := by
  have h := ((hasDerivAt_line A x).sub_const (d n)).fun_div (hasDerivAt_id' x) hx.ne'
  change HasDerivAt (fun y : ℝ => (line A y - d n) / y)
    ((slopePoly A x * x - (line A x - d n)) / x ^ 2) x
  simpa only [mul_one] using! h

/-- Work on a compact interval starting at the evaluation point, away from zero. -/
theorem radial_le_mid {A : Matrix (Fin n) (Fin n) ℝ} (hs : DriftSign A)
    {t : ℝ} (ht : 0 < t) (hu : t ≤ 1 / 2) : radial A t ≤ radial A (1 / 2) := by
  have hm : MonotoneOn (radial A) (Set.Icc t (1 / 2)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t (1 / 2))
      (f' := fun x => drift A x / x ^ 2) ?_ ?_ ?_
    · intro x hx
      exact (hasDerivAt_radial A (ht.trans_le hx.1)).continuousAt.continuousWithinAt
    · intro x hx
      have hmem : x ∈ Set.Icc t (1 / 2) := interior_subset hx
      exact (hasDerivAt_radial A (ht.trans_le hmem.1)).hasDerivWithinAt
    · intro x hx
      have hmem : x ∈ Set.Icc t (1 / 2) := interior_subset hx
      exact div_nonneg (hs x (ht.trans_le hmem.1) hmem.2) (sq_nonneg _)
  exact hm ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu

theorem halfChord_of_midpoint {A : Matrix (Fin n) (Fin n) ℝ} (hs : DriftSign A)
    (hmid : line A (1 / 2) ≤ (1 - 1 / 2) * d n + (1 / 2) * A.permanent) :
    HalfChord A := by
  intro t ht hu
  rcases ht.eq_or_lt with he | hp
  · subst t
    simp [line_zero, d]
  have h := radial_le_mid hs hp hu
  unfold radial at h
  have hm : (line A (1 / 2) - d n) / (1 / 2) ≤ A.permanent - d n := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 1 / 2)).mpr
    linarith only [hmid]
  have hle := (div_le_iff₀ hp).mp (h.trans hm)
  linarith only [hle]

/-- In a derivative range only the final prefix is needed. -/
theorem total_of_log_gate {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {U E : ℝ} (hs : DriftSign A) (htest : TotalTest A U)
    (he : Real.exp E ≤ profile A 1) (hgate : Real.log (1 + max U 0) ≤ E) :
    HalfChord A := by
  exact halfChord_of_midpoint hs (weighted_to_chord (t := 1 / 2) (by norm_num) le_rfl
    (weighted_mid_of_total htest) (payment_of_log he hgate))

end LihWang.WX02
