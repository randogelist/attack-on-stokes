import LihWang.WX02.Spine.Matching
import LihWang.WX02.Spine.Survival

/-! §43. Extract columns from the largest label downwards. At level r the first
r columns can still be chosen. The other columns are fixed. The resulting
normalization is a permanent with r identical columns divided by r factorial.
The telescope below is exact and the individual gain inequalities are separate. -/

noncomputable section
namespace LihWang.WX02
open Finset
variable {n : ℕ}
section Extraction
variable (A : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ)

def extracted (r : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if j.val < r then
    ∑ h : Fin n, if h.val < r then A i h * y h else 0
  else A i j

def tiltProduct (y : Fin n → ℝ) (r : ℕ) : ℝ :=
  ∏ j : Fin n, if j.val < r then y j else 1

/-- At r=0 all columns have been extracted. The factor at order zero is one. -/
def level (r : ℕ) : ℝ :=
  Real.log (((extracted A y r).permanent / (r.factorial : ℝ)) *
    (if r = 0 then 1 else d r) / (tiltProduct y r * d n))

def stepGain (r : ℕ) : ℝ := level A y (r - 1) - level A y r

theorem level_zero : level A y 0 = Real.log (profile A 1) := by
  have he : extracted A y 0 = A := by
    ext i j
    simp [extracted]
  rw [level, he, profile_one]
  simp [tiltProduct]

/-- At the initial stage each permutation gives the same product. -/
theorem extracted_top :
    (extracted A y n).permanent =
      (n.factorial : ℝ) * ∏ i : Fin n, ∑ j : Fin n, A i j * y j := by
  unfold Matrix.permanent
  calc
    _ = ∑ _σ : Equiv.Perm (Fin n), ∏ i : Fin n, ∑ j : Fin n, A i j * y j := by
      refine Finset.sum_congr rfl ?_
      intro σ _
      apply Fintype.prod_equiv σ
      intro i
      simp only [extracted, Fin.isLt, if_true]
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin]

theorem level_top (hn : 0 < n) (hy : ∀ i, 0 < y i) :
    level A y n =
      Real.log ((∏ i : Fin n, ∑ j : Fin n, A i j * y j) / ∏ j : Fin n, y j) := by
  have hd := d_pos n hn
  have hf : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have ht : tiltProduct y n = ∏ j : Fin n, y j := by
    simp only [tiltProduct, Fin.isLt, if_true]
  have hp : 0 < ∏ j : Fin n, y j := Finset.prod_pos fun i _ => hy i
  rw [level, extracted_top, if_neg hn.ne', ht]
  apply congrArg Real.log
  field_simp <;> ring

theorem level_telescope (m : ℕ) :
    level A y 0 = level A y m + ∑ r ∈ range (m + 1), stepGain A y r := by
  induction m with
  | zero => simp [stepGain]
  | succ m ih =>
      have he : stepGain A y (m + 1) = level A y m - level A y (m + 1) := by
        simp [stepGain]
      rw [Finset.sum_range_succ, he]
      linarith only [ih]

theorem telescope :
    Real.log (profile A 1) = level A y n +
      ∑ r ∈ range (n + 1), stepGain A y r := by
  rw [← level_zero A y]
  exact level_telescope A y n

end Extraction

/-- The levels r=0 and r=1 are padding. They can be assigned weight zero.
Using a bound for each of the individual differences avoids assuming the
summed endpoint estimate. -/
structure Stages (A : Matrix (Fin n) (Fin n) ℝ) where
  tilt : Fin n → ℝ
  weight : ℕ → ℝ
  tilt_pos : ∀ j, 0 < tilt j
  endpoint_pos : 0 < profile A 1
  nonneg : ∀ r ∈ range (n + 1), 0 ≤ weight r
  local_gain : ∀ r ∈ range (n + 1),
    gainCoeff r * weight r ≤ stepGain A tilt r

namespace Stages
variable {A : Matrix (Fin n) (Fin n) ℝ} (S : Stages A)

def value : ℝ := energy (range (n + 1)) (level A S.tilt n) S.weight

theorem lower : Real.exp S.value ≤ profile A 1 :=
  energy_lower S.endpoint_pos (telescope A S.tilt) S.local_gain

theorem of_variance
    (h : 68 / 100 * variance A ≤
      2 * level A S.tilt n + ∑ r ∈ range (n + 1), S.weight r) :
    34 / 100 * variance A ≤ S.value :=
  energy_floor S.nonneg h

end Stages

/-- Pass from the actual stage identity to its local inequality using (90)
and a truncated family in (91). The full path identity is an input. -/
theorem local_gain_of_paths (A : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ)
    {ι π : Type*} [DecidableEq ι] {s : Finset ι}
    {r : ℕ} {P Q : ι → ι → Finset π} {w z : ι → ι → π → ℝ}
    {Z : ℝ} {p a : ι → ℝ} {joint : ι → ι → ℝ} {x : ℕ → ℝ}
    (hr : 0 < r) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hsub : ∀ i ∈ s, ∀ j ∈ s, P i j ⊆ Q i j)
    (hw : ∀ i ∈ s, ∀ j ∈ s, ∀ b ∈ Q i j, 0 ≤ w i j b)
    (hfull : pathKernel Q w z Z p = survivalKernel p joint)
    (hx : ∑ h ∈ range r, x h = 1) (ha1 : ∑ i ∈ s, p i * a i = 1)
    (hm : survivalQuad s joint a = 1 - ∑ h ∈ range r, (x h) ^ 2)
    (hg : gainCoeff r * (∑ h ∈ range r, (x h - 1 / (r : ℝ)) ^ 2) ≤ stepGain A y r) :
    gainCoeff r * pathBound s P w z Z p a (r : ℝ) ≤ stepGain A y r := by
  have he := survival_of_factorial_moment hr hx ha1 hm
  have hn : 0 ≤ survivalQuad s (survivalKernel p joint) a - 1/(r : ℝ) := by
    rw [he]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h := pathBound_le ha hsub hw hfull hn
  rw [he] at h
  exact (mul_le_mul_of_nonneg_left h (gainCoeff_nonneg r)).trans hg

end LihWang.WX02
